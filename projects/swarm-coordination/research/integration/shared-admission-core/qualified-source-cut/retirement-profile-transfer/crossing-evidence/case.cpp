#include "ReservationTable.h"
#include <cassert>
#include <array>
#include <cstdlib>

struct Graph : BasicGraph {
    Graph() { types.assign(25, "Travel"); rows=cols=5; }
    bool load_map(string) override { return false; }
};

struct BasicSystem {
    int num_of_drives, timestep, k_robust;
    vector<Path> paths;
    vector<std::array<int,25>> profile; // latest positive visit per actor and cell
    void update_initial_constraints(list<tuple<int,int,int>> &) const;
};
#include "recent.inc"

using Trips = list<tuple<int,int,int>>;
constexpr int gate=12, other=4;
bool transition_ok(int from,int to) {
    return from==to || std::abs(from/5-to/5)+std::abs(from%5-to%5)==1;
}
ReservationTable table(const BasicSystem& sys, const Graph& g, int window, int requester) {
    Trips exported;
    sys.update_initial_constraints(exported);
    ReservationTable rt(g);
    rt.map_size=g.types.size(); rt.num_of_agents=sys.num_of_drives;
    rt.window=window; rt.k_robust=sys.k_robust;
    rt.prioritize_start=false; rt.use_cat=false;
    rt.build(vector<Path*>(sys.num_of_drives,nullptr),exported,{},requester,
             sys.paths[requester][sys.timestep].location);
    return rt;
}

// Independent full-history law, not a transcription of RHCR's compressed
// recent-occurrence loop; the native start-of-mission origin convention is explicit.
int oracle(const BasicSystem& sys, const Graph& g, int window, int requester,int loc) {
    int release=0;
    if (g.types[loc]=="Magic") return 0;
    for(int i=0;i<sys.num_of_drives;++i) if(i!=requester)
        for(int t=1;t<=sys.timestep;++t)
            if(sys.paths[i][t].location==loc && sys.timestep-t<sys.k_robust)
                release=std::max(release, std::min(window,t+sys.k_robust+1-sys.timestep));
    return release;
}
void initial_profile(BasicSystem& s) {
    s.profile.assign(s.num_of_drives, {});
    for(int a=0;a<s.num_of_drives;++a)
        for(int t=1;t<=s.timestep;++t) {
            int loc=s.paths[a][t].location;
            if(loc>=0) s.profile[a][loc]=t;
        }
}
int compact_release(const BasicSystem& s,const Graph& g,int w,int applicant,int cell) {
    if(g.types[cell]=="Magic") return 0;
    int latest=0;
    for(int a=0;a<s.num_of_drives;++a)
        if(a!=applicant) latest=std::max(latest,s.profile[a][cell]);
    if(latest==0 || s.timestep-latest>=s.k_robust) return 0;
    return std::min(w, latest+s.k_robust+1-s.timestep);
}
long queries=0;
bool admit(const BasicSystem& sys,const Graph& g,int window,int requester,int loc,int dt) {
    auto rt=table(sys,g,window,requester);
    int from=sys.paths[requester][sys.timestep].location;
    int native_release=rt.getHoldingTimeFromCT(loc);
    bool native=!rt.isConstrained(from,loc,dt);
    assert(native_release==oracle(sys,g,window,requester,loc));
    assert(native_release==compact_release(sys,g,window,requester,loc));
    assert(native==(dt>=native_release));
    ++queries;
    return native;
}
void tick(BasicSystem& s, const Graph& g, const std::array<int,4>& pos) {
    assert(s.num_of_drives==4);
    for(int i=0;i<4;++i) {
        assert(transition_ok(s.paths[i].back().location,pos[i]));
        for(int j=0;j<i;++j) {
            assert(g.types[pos[i]]=="Magic" || pos[i]!=pos[j]);
            assert(pos[i]!=s.paths[j].back().location || pos[j]!=s.paths[i].back().location);
        }
    }
    for(int i=0;i<4;++i) s.paths[i].emplace_back(pos[i],s.timestep+1);
    ++s.timestep;
    for(int i=0;i<4;++i) s.profile[i][pos[i]]=s.timestep;
}
BasicSystem prefix(Graph& g,int old_visit) {
    BasicSystem s{4,0,2,vector<Path>(4),{}};
    const std::array<int,4> start{11,13,17,3};
    for(int i=0;i<4;++i) s.paths[i].emplace_back(start[i],0);
    initial_profile(s);
    for(int t=1;t<=10;++t) {
        auto pos=start;
        pos[0]=t<old_visit?11:(t==old_visit?gate:7);
        tick(s,g,pos);
    }
    return s;
}
void linked_cases() {
    Graph g;
    for(int old_visit:{8,9}) for(int first:{11,12}) {
        auto s=prefix(g,old_visit);
        assert(s.paths[0][10].location==7);
        bool early=admit(s,g,5,1,gate,1);
        assert(early==(old_visit==8));
        assert(admit(s,g,5,1,gate,2));
        const std::array<int,4> idle{7,13,17,3};
        const std::array<int,4> through{7,gate,17,3};
        if(first==11 && !early) {
            cout<<"first refused: last old visit "<<old_visit<<", request 11\n";
            continue;
        }
        // Execute the selected visit in the discrete motion fixture.  The next
        // native replan is driven by this actual fixture history, not by a clone.
        if(first==12) tick(s,g,idle);
        assert(admit(s,g,5,1,gate,1));
        tick(s,g,through);
        while(s.timestep<13) tick(s,g,idle);
        assert(s.paths[1].back().location==13);
        bool available14=admit(s,g,5,2,gate,1);
        assert(available14==(first==11));
        assert(admit(s,g,5,2,gate,2));
        assert(admit(s,g,5,3,other,1));
        auto pos=idle;
        pos[3]=other; // separately owed crossing completes at exactly 14
        if(available14) pos[2]=gate;
        tick(s,g,pos);
        pos[2]=17;
        if(!available14) {
            assert(admit(s,g,5,2,gate,1));
            pos[2]=gate;
        }
        tick(s,g,pos);
        assert(s.paths[3][14].location==other);
        assert(s.paths[2][available14?14:15].location==gate);
        cout<<"old visit "<<old_visit<<", first "<<first
            <<", second "<<(available14?14:15)<<", separate 14\n";
    }
}
void bounded_sweep() {
    // These are reservation-history input probes, not all graph paths.
    Graph g;
    for (bool magic:{false,true}) {
        g.types[gate]=magic?"Magic":"Travel";
        for(int k=0;k<=5;++k) for(int t=0;t<=5;++t)
          for(int m=0;m<(1<<(t+1));++m) for(int n=0;n<(1<<(t+1));++n) {
            BasicSystem s{3,t,k,vector<Path>(3),{}};
            for(int j=0;j<=t;++j) {
                s.paths[0].emplace_back((m>>j)&1?gate:7,j);
                s.paths[1].emplace_back((n>>j)&1?gate:13,j);
                s.paths[2].emplace_back(17,j);
            }
            initial_profile(s);
            for(int a:{0,2}) for(int w:{1,2,5}) {
                for(int dt=1;dt<=w;++dt) admit(s,g,w,a,gate,dt);
                admit(s,g,w,a,other,1);
            }
        }
    }
}
int main() {
    Graph g; int tag, arrival;
    while(std::cin >> tag >> arrival) {
        BasicSystem s{3,15,2,vector<Path>(3),{}};
        for(int t=0;t<=15;++t) {
            int x; assert(bool(std::cin >> x));
            s.paths[0].emplace_back(x,t);
            s.paths[1].emplace_back(6,t);
            s.paths[2].emplace_back(24,t);
        }
        initial_profile(s);
        bool ok=admit(s,g,5,1,7,arrival-15);
        assert(ok==(tag || arrival==17));
        cout<<"RHCR carry admission: veto "<<tag<<" arrival "<<arrival<<" allow "<<ok<<"\n";
    }
    assert(queries==4);
}

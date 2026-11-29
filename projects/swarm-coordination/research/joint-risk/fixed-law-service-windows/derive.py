"""Patch the verified held-in harness at unique anchors, not a pinned library."""
from pathlib import Path
import sys
p=Path(sys.argv[1]).read_text()
def once(a,b):
    global p
    assert p.count(a)==1
    p=p.replace(a,b)
once(' for(I release:{85,86,87,88})for(bool lateral:{false,true})for(bool readAvailable:{false,true})\n for(const std::string message:{"grant","other","lost"})\n for(const std::string arm:{"guard","direct"}){',
''' for(int theta:{0,1}) for(int cue:{0,1}) for(int latent:{0,1,2,3}){
   const I release=87;
   const bool lateral=true,readAvailable=true;
   const std::string message="grant",arm="guard";''')
once('if(message=="lost")signal.mean=', 'if(message=="lost" || (now==85. && latent==0))signal.mean=')
once('   // Execute ordinary authorized topic;', '''   // A previously owed report at a separate application endpoint is
   // attempted before the booking cut. Its outcome is evaluator-only.
   bool oldSuccess=false;
   w.b.endpoints["Base:8"].push_back({"Base"});
   w.app.callbacks["Base:8"]=[&](auto src,auto,auto,auto b){
      assert(src=="Maint" && b=="E");
      oldSuccess=true;
   };
   now=85.;
   w.b.incomingMsgs.push_back({"Maint","Base","E",8});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty());
   // The booking actor can bind only the next named qualified callback.
   int qualifiedView=-1;
   w.b.endpoints["Base:9"].push_back({"Base"});
   w.app.callbacks["Base:9"]=[&](auto src,auto,auto,auto b){
      assert(src=="Maint" && (b=="0" || b=="1"));
      qualifiedView=int(b[0]-'0');
   };
   now=86.25;
   w.b.incomingMsgs.push_back({"Maint","Base",std::to_string(cue),9});
   w.b.DispatchMessages();
   assert(w.b.incomingMsgs.empty() && qualifiedView==cue);
   // Execute ordinary authorized topic;''')
once("   std::cout<<release<<' '", '''   assert(finish && seenDistance==Rat(1,2) && oldSuccess==(latent!=0));
   const bool late = latent==0 || (latent==1 && cue==theta);
   std::cout<<"ROW "<<theta<<' '<<latent<<' '<<qualifiedView<<' '
            <<oldSuccess<<' '<<(late?16:15)<<' '<<d1<<' '<<(payload==report)<<' '
            <<seenDistance.n<<' '<<seenDistance.d<<' ';
   std::cout<<release<<' ' ''')
print(p)

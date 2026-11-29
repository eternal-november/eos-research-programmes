"""Independent trace evaluator: no import of controller, adapter, or acceptance oracle."""
import json,sys
from collections import Counter
from copy import deepcopy

TOK={'P:b1':[11,1,1],'Q:a2':[10,2,2]}
LEGACY='old-gate-duty:epoch7:{A,B}'

def require(p,msg):
    if not p:
        raise ValueError(msg)
def app_proof(label,events,pos):
    if label.startswith('warehouse'):
        require(events[pos-1][0:2]==['warehouse_call','apply'],'missing native apply result')
        _,_,args,kw,before,after,out=events[pos-1]
        if out is None:
            return None
        require(out[0] in ('fresh','historical'),'invalid receipt response')
        require(len(after['receipt'])==1,'missing named record')
        k,l,t,r=after['receipt'][0]
        require(k=='old-42' and l==LEGACY,'wrong exact duty')
        require(after['motion'][t-1]==[t,out[1][1],r] and json.loads(r)==out[1],
                'no exact match to native effect')
        require(args[3]==events[pos][1][1], 'reply cut does not match worker')
        return {'subject':k,'kind':'exact','witness':out[1]}
    if events[pos-1][0]=='brake_issue':
        require(events[pos-1][-1] is None, 'response not sourced')
        return None
    return brake_proof(events,pos)
def brake_proof(events,pos):
    x=events[pos-1]
    require(x[0:3]==['brake_call','actuator.db','observe'],'not a source terminal read')
    v=x[-1]['plant'][0]
    t,k,p,f=x[-2]
    require([t,k,p,f]==[v[3],v[4],v[0],v[1]],'false plant observation')
    if t==3 and p==f==0 and abs(v[2])<=4:
        return {'subject':'formation','kind':'terminal','witness':[t,0,0]}
    return None

def audit(row):
    label,case,method,_=row
    events=row[3]
    wh=label.startswith('warehouse')
    active=None
    last_grant=None
    to_request={}
    brake_live={'plant':[[1,1,0,0,0,3]],'effects':[]}
    side=[]
    commits=[]
    settled=Counter()
    served=[]
    frames={}
    for pos,e in enumerate(events):
        tag=e[0]
        if tag=='frames':
            frames=e[-1]
        if tag=='warehouse_call':
            _,op,args,kw,pre,post,out=e
            require(last_grant is None or last_grant==pre,'torn source continuation')
            last_grant=post
            if op=='ambient' and args==[3]:
                require(len(post['motion'])==len(pre['motion'])+1 and
                        json.loads(post['motion'][-1][-1])==out==[2,3,3,4],
                        'side actual move missing')
                if frames.get('2')=='Q:s0':
                    side.append(2)
            if op=='apply':
                who,epoch,actor,t,crash,arm=args
                if t>0:
                    require(TOK.get(frames.get(str(t)))==[who,epoch,actor],
                            'no matching received request')
                if pre['receipt']!=post['receipt']:
                    require(not pre['receipt'] and len(post['receipt'])==1,'repeated old effect')
                    require(pre['lease']==[[who,epoch,actor]],'bad effect authority')
                    require(post['origins']==[['old-42',who,epoch,actor,t]],'wrong effect provenance')
                    k,law,tick,body=post['receipt'][0]
                    require(k=='old-42' and law==LEGACY and len(post['motion'])==len(pre['motion'])+1
                            and post['motion'][-1]==[tick,actor,body],'invented effect')
                    require(json.loads(body)[2:]==[2,actor+1],'wrong gate')
                    commits.append((t,epoch))
                elif out is not None:
                    require(out[0]!='fresh','claimed new effect without source commit')
                    if out[0]=='historical':
                        require(post==pre,'read-only replay created an effect')
        elif tag=='brake_issue':
            _,t,gen,act,erased,kill,pre,post,reply=e
            require(pre==brake_live,'torn same-actuator continuation')
            state=pre['plant'][0]
            require(gen==state[4] and t==state[3] and
                    (act==0 or (act==1 and state[5]&2) or (act==-1 and state[5]&1)),
                    'unpermitted brake')
            require(post['effects']==pre['effects']+[[t,gen,act,int(erased)]],'missing physical pulse')
            p,f,g,*_=state
            pnext=max(0,p-int(act==1 and not erased))
            fnext=max(0,f-int(act==-1 and not erased))
            gn=g+f-p+fnext-pnext
            require(post['plant']==[[pnext,fnext,gn,t+1,gen,state[5]]],'wrong brake poststate')
            require(abs(gn)<=4,'unsafe gap') # integer cuts; not continuous clearance
            require((reply is None) == kill,'wrong coordinator reply availability')
            commits.append((t,gen))
            brake_live=post
        elif tag=='brake_call' and e[1]=='actuator.db':
            require(e[2] in ('replace','observe'),'unexpected source command')
            if e[2]=='replace':
                require(e[4]=='replaced' and e[3][0]>brake_live['plant'][0][4]
                        and e[5]['effects']==brake_live['effects']
                        and e[5]['plant']==[brake_live['plant'][0][:4]+e[3]],
                        'illegal actuator generation change')
                brake_live=e[5]
            else:
                require(e[5]==brake_live,'observer from a different actuator history')
        elif tag=='brake_call' and e[1:3]==['side-actuator.db','apply']:
            require(e[-1]['effects']==[[0,0,1,0]] and
                    e[-1]['plant'][0][:4]==[0,0,-1,1],'side brake not attained')
            side.append(1)
        elif tag=='begin':
            require(active is None,'nested scope')
            _,d,side_due,cuts=e
            require((d['subject'],d['kind'],d['deadline']) in
                    ({('old-42','exact',6)} if wh else {('formation','terminal',3),('pulse-1','exact',3)}),
                    'wrong stakeholder duty')
            require(side_due==(2 if wh else 1),'wrong side deadline')
            require(cuts==([5,6] if wh else [3] if d['subject']=='pulse-1' and len(served)>0 else [2,3]),
                    'wrong decision schedule')
            active=(d,side_due,cuts)
            to_request={}
            cursor=0
        elif tag in ('apply','observe'):
            require(active is not None,'record outside supplied scope')
            d,side_due,cuts=active
            if tag=='observe':
                cut=cuts[cursor]
                cursor+=1
                truth=None if wh else brake_proof(events,pos)
            else:
                cut=cuts[cursor-1]
                require(e[1][1]==cut,'action at wrong cut')
                truth=app_proof(label,events,pos)
            require(truth==e[-1],'runtime evidence not from current matched source')
            if truth is not None and cut<=d['deadline'] and (truth['subject'],truth['kind'])==(d['subject'],d['kind']):
                to_request[json.dumps(truth,sort_keys=True)]=cut
        elif tag=='return':
            require(active is not None,'response without duty')
            d,sd,_=active
            require(len(side)==1 and side[0]<=sd,'not on-time independent service')
            if e[1]=='settled':
                require(json.dumps(e[-1],sort_keys=True) in to_request,'settlement without delivered evidence')
                settled[d['kind']]+=1
                if wh:require(len(commits)==1,'old named effect count')
            elif e[1]=='unresolved':
                require(e[-1] is None and not to_request,'ignored earned same-cut positive evidence')
            else:
                raise ValueError('unexpected verdict')
            served.append(e[1])
            active=None
    require(active is None and len(served)>=1 and len(side)==1,'unfinished case')
    if wh:
        require(len(served)==1 and (settled['exact']==0 if label.endswith('tight') else settled['exact']==1),
                'wrong positive arm')
    else:
        require(settled['exact']==0,'historical pulse inferred from terminal evidence')
        require((settled['terminal']==1)==(case[1]=='fresh' and not case[4]),'wrong bounded service outcome')
    return tuple(served)

def mutations(row):
    for ix,e in enumerate(row[3]):
        ch=[]
        if e[0] in ('apply','observe') and e[-1] is not None:
            # Keep all physical source rows and the claimed verdict. The
            # observer/reply path no longer delivered the proof to the actor.
            v=deepcopy(e)
            v[-1]=None
            ch.append(('proof_missing_at_actor',v))
        if e[0]=='return' and e[1]=='settled':
            v=deepcopy(e)
            v[-1]['witness'][0]+=1
            ch.append(('claim_not_delivered',v))
        if e[0]=='warehouse_call' and e[1]=='apply' and e[4]['receipt']!=e[5]['receipt']:
            v=deepcopy(e)
            v[5]['receipt'][0][0]='same-motion-other-duty'
            ch.append(('wrong_named_effect',v))
            v=deepcopy(e)
            v[4]['lease'][0][1]+=1
            ch.append(('old_native_generation',v))
        if e[0]=='frames' and row[0]=='warehouse':
            v=deepcopy(e)
            v[-1]['2']='-'
            ch.append(('independent_report_missing',v))
        if e[0]=='brake_issue' and e[1]==2:
            v=deepcopy(e)
            v[-2]['plant'][0][2]+=1
            ch.append(('falsified_motion',v))
        if e[0:3]==['brake_call','actuator.db','observe'] and e[-2][0]==3:
            v=deepcopy(e)
            v[-2][0]=4
            ch.append(('late_native_observation',v))
        if e[0]=='begin' and row[0]=='brake' and e[1]['kind']=='terminal':
            v=deepcopy(e)
            v[1]['kind']='exact'
            ch.append(('wrong_obligation_kind',v))
        for name,v in ch:
            a=deepcopy(row)
            a[3][ix]=v
            yield name,a

def main():
    counts=Counter()
    alternatives=Counter()
    paired={}
    for line in open(sys.argv[1],encoding='utf-8'):
        row=json.loads(line)
        out=audit(row)
        counts[row[0]]+=1
        key=(row[0],tuple(row[1]))
        if key in paired:require(paired[key]==out,'matched baselines disagree')
        paired[key]=out
        for name,changed in mutations(row):
            try:audit(changed)
            except ValueError:alternatives[name]+=1
            else:raise AssertionError(f'mutation survived: {name}')
    print('raw cases',dict(sorted(counts.items())))
    print('independent predicate rejects',dict(sorted(alternatives.items())))
if __name__=='__main__':
    main()

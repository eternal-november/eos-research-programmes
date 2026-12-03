
import {advance,generate,prepareTarget,SourceProcedureError,UnsupportedObjective,checkObjective,acceptsTerminal,terminalContribution,solve,emit} from "./core.mjs";
import {composeTarget,compileForTarget,compileComposed,MissingDelivery} from "./target.mjs";
import {elaborateSpecification,MissingStateValue,conditionScore} from "./specification.mjs";
import {elaborateSampledFlow} from "./sampled-flow.mjs";
import {elaborateWorldTables,TableError} from "./world-tables.mjs";
import {elaborateEdgeRules,checkEdgeRules,takeEdge} from "./edge-rules.mjs";
import {OpenKernelCase} from "./world.mjs";
import {elaborateResponses} from "./response-monitor.mjs";
import {eventContinuation} from "./event-pullback.mjs";
import {deriveWorldView} from "./world-view.mjs";
import {prepareOfferInteraction,UnjustifiedInteraction} from "./offer-target.mjs";
import {elaborateWorldFamily,indexWorldFamily} from "./world-parameters.mjs";
import {deriveRetainedPrefix,checkOpenPrefix} from "./retained-prefix.mjs";
import {makeAnchorRows} from "./command-law-slices.mjs";
import {isStochasticAuthority,elaborateStochasticAuthority,evaluateStochasticAuthority} from "./stochastic-authority.mjs";
import {decodeComparison,deriveReferenceCursor} from "./causal-reference-cursor.mjs";
import {deriveProjectionDemand} from "./projection-demand.mjs";
import {compileContexts,coarsenSupportGraph,boundedTableQuery,decodeTable,OutsideTableProfile} from "./table-constraints.mjs";

function inputIsClosedOfferWorld(raw){
 const w=raw.worldDescription;
 return w&&Object.values(w.cells??{}).every(t=>Array.isArray(w.sorts?.[t]))&&
   Object.values(w.modules??{}).every(c=>Object.values(c).every(o=>!Object.hasOwn(o,"provider")&&!Object.hasOwn(o,"openCases")));
}
// This records the supplied model premises. It neither certifies that the
// premises are true of a device nor authenticates a running installation.
function manifest(raw,{rows,phase}={}) {
 if(Object.hasOwn(raw.specification??{},"conditionalFloors"))
   return {status:"unresolved",holes:[{requires:{sort:"checked weighted prefix for conditional floors"}}]};
 let suppliedWorld,wiring,family,familyReceipt,usesProjectedOutcomes,projection,commandScopes,flow;
 if(Object.hasOwn(raw.target??{},"rowSemantics")&&raw.target.rowSemantics!==undefined&&
    (raw.target.rowSemantics!=="admitted-delivery"||raw.semantics!=="support"||!["exact","outer"].includes(raw.interpretation)))
   return {status:"invalid-target",reason:"admitted-delivery rows require a support interpretation"};
 if(Object.hasOwn(raw,"worldDescription")){
   if(Object.hasOwn(raw,"world"))return {status:"invalid-world",reason:"world supplied twice"};
   suppliedWorld=structuredClone(raw.worldDescription);
   if(raw.semantics!==suppliedWorld?.semantics)return {status:"invalid-world",reason:"different world interpretation"};
   if(suppliedWorld?.kind==="sampled-affine-flow"){
     if(raw.semantics!=="support"||raw.interpretation!=="outer")
       return {status:"invalid-world",reason:"sampled flow requires outer support"};
     flow=elaborateSampledFlow(suppliedWorld,raw.specification,raw.target,raw.initial);
     if(flow.status!=="checked")return flow;
     raw={...raw,world:flow.world,target:flow.target};
   }else{
     const expanded=elaborateWorldFamily(suppliedWorld,raw.worldProviders);
     if(!["ordinary","elaborated-family"].includes(expanded.status))return expanded;
     if(expanded.status==="elaborated-family")family=expanded;
     const lowered=family?family.worlds[0]:elaborateWorldTables(suppliedWorld,raw.worldProviders,{captureScopes:!!rows});
     if(lowered.status!=="checked")return lowered;
     wiring=lowered.wiring;usesProjectedOutcomes=lowered.usesProjectedOutcomes;
     commandScopes=lowered.commandScopes;
     raw={...raw,world:lowered.world};
   }
 }
 if(!flow&&["flowSafety","flowGoal"].some(k=>Object.hasOwn(raw.specification??{},k)))
   return {status:"invalid-specification",reason:"flow assertions require a continuous interpretation"};
 let typed=elaborateSpecification(raw);
 if(typed.status!=="checked")return typed;
 if(flow){
   const original=typed.input.doctrine;
   typed={...typed,input:{...typed.input,doctrine:{...original,done:x=>original.done(x)&&flow.goal(x)}},
     assertion:{...typed.assertion,flow:flow.flowAssertion}};
 }
 if(family){
   if(!typed.assertion||Object.hasOwn(raw.target??{},"eventProtocol"))
     return {status:"unresolved",holes:[{requires:{sort:"authored specification and common command interface for world family"}}]};
   const floors=typed.input.doctrine.floors, groups=floors.length;
   const indexed=indexWorldFamily(family,typed.input.initial,groups);
   if(indexed.status!=="indexed")return indexed;
   familyReceipt={bindings:family.bindings,groupsPerBinding:groups,
     authoredFloors:floors.map(String),initial:typed.input.initial.map(z=>({x:structuredClone(z.x),g:z.g,w:String(z.w)}))};
   typed={...typed,input:{...typed.input,initial:indexed.initial,world:indexed.world,
      doctrine:{...typed.input.doctrine,floors:family.bindings.flatMap(()=>floors)}}};
 }
 let nativeEvents;
 if(Object.hasOwn(raw.target??{},"eventProtocol")){
   if(!inputIsClosedOfferWorld(raw)||!typed.assertion||Object.hasOwn(raw.specification??{},"during")||
      Object.hasOwn(raw.specification??{},"responses"))return {status:"unresolved",holes:[{requires:{sort:"closed authored offer-world and supported cut assertions"}}]};
   const offer=prepareOfferInteraction(typed.input);
   if(offer.status!=="checked")return offer;
   nativeEvents=offer.nativeEvents;typed={...typed,input:offer.input};
 }
 try{checkObjective(typed.input.semantics,typed.input.doctrine,typed.assertion);}catch(e){if(e instanceof UnsupportedObjective)return e.result();throw e;}
 let commands;
 try {commands=[...new Set(generate(typed.input.world,typed.input.source).effects.map(e=>e.name))];}
 catch(e){if(e instanceof SourceProcedureError)return e.result();throw e;}
 const clauses=Object.hasOwn(raw.specification??{},"during")?raw.specification.during:[];
 if(usesProjectedOutcomes){
   if(!typed.assertion||raw.interpretation!=="outer"||nativeEvents||family||
      !Array.isArray(clauses)||clauses.length)
     return {status:"unresolved",holes:[{requires:{sort:"outer support projection with authored fields and qualified effects"}}]};
   projection=deriveProjectionDemand(typed.input.world,commands,typed.assertion);
   if(projection.status!=="derived")return projection;
   const bound=elaborateWorldTables(suppliedWorld,raw.worldProviders,{projection});
   if(bound.status!=="checked")return bound;
   projection={...projection,warrants:bound.warrants};
   typed={...typed,input:{...typed.input,world:bound.world}};
 }
 const checked=elaborateEdgeRules(clauses,typed.input.world,new Set(commands));
 if(checked.status!=="checked")return checked;
 const responses=elaborateResponses(raw.specification,commands,typed.input.target);
 if(responses.status!=="checked")return responses;
 let input={...typed.input,edgeRules:checked.rules,responseRules:responses.rules};
 if(rows&&typed.assertion&&inputIsClosedOfferWorld(raw)&&!family&&!nativeEvents&&!projection)
   input=rows.use(input,commandScopes,phase);
 const generated=generate(input.world,input.source,input.edgeRules,input.cutGuard);
 const reasoning=responses.rules.length?{...generated,traceObligations:responses.rules}:generated;
 const evidence=input.premises??{};
 const positions=["initial","mission",...(nativeEvents??commands).map(op=>"world:"+op),...commands.map(op=>"target:"+op)];
 const missing=positions.filter(key=>typeof evidence[key]!=="string"||!evidence[key].length);
 if(missing.length)return {status:"unresolved",holes:missing.map(position=>({requires:{sort:"identified semantic premise",position}}))};
 return {status:"checked",reasoning,received:{
   semantics:input.semantics, interpretation:input.interpretation,
   source:structuredClone(input.source), target:structuredClone(input.target),
   floors:input.doctrine.floors.map(x=>x.toString()),
   deps:Object.fromEntries(positions.map(key=>[key,evidence[key]])),
   ...(typed.assertion?{assertion:typed.assertion}:{}),
   ...(suppliedWorld?{worldDescription:suppliedWorld}:{}),
   ...(familyReceipt?{worldFamily:familyReceipt}:{}),
   ...(projection?{projection:{retained:projection.retained,operations:projection.operations,
      warrant:"qualified outer joint outcome law",providers:projection.warrants}}:{}),
   ...(wiring?.length?{wiringCompletion:wiring}:{}),
   ...(checked.rules.length?{transitionObligations:checked.rules}:{}),
   ...(responses.rules.length?{responseObligations:responses.rules}:{})
 },commands,input};
}
function synthesisWorldView(meta,raw,options){
 if(options===undefined)return {status:"checked",input:meta.input};
 if(meta.received.worldFamily)return {status:"unresolved",holes:[{requires:{sort:"a world view qualified across every completion"}}]};
 if(Object.hasOwn(raw.target??{},"eventProtocol"))return {status:"unresolved",holes:[{requires:{sort:"world view preserving microstep offer obligations"}}]};
 if(!Object.hasOwn(raw,"worldDescription")||raw.interpretation!=="exact"||!meta.received.assertion||
    meta.input.edgeRules.length||!Array.isArray(options?.retain))
   return {status:"unresolved",holes:[{requires:{sort:"exact authored finite world and preserved assertions for world view"}}]};
 const lost=Object.keys(meta.received.assertion.fields).filter(k=>!options.retain.includes(k));
 if(lost.length)return {status:"unresolved",holes:lost.map(field=>({requires:{sort:"retained source field",field}}))};
 const view=deriveWorldView({description:meta.received.worldDescription,world:meta.input.world,
   semantics:meta.input.semantics,operations:meta.commands,retain:options.retain,maxStates:options.maxStates});
 if(view.status!=="derived")return view;
 if(meta.input.initial.some(z=>!view.admissible(z.x)))return {status:"invalid-entry-population"};
 return {status:"checked",proof:view.proof,
   input:{...meta.input,world:view.world,initial:meta.input.initial.map(z=>({...z,x:view.project(z.x)}))}};
}
function prepareAuthority(raw){
 const game=elaborateStochasticAuthority(raw);
 if(game.status!=="checked")return game;
 const meta=manifest(game.lower);
 if(meta.status!=="checked")return meta;
 return {status:"checked",game,meta,receipt:{...meta.received,authority:game.scope}};
}
function checkAuthorityImage(context,image,{captureDelivery=false,captureNativeScope=false,diagnose=false}={}){
 const {game,meta}=context;
 const candidate={image,receipt:meta.received,claimed:game.doctrine.floors.map(()=>"0")};
 const safety=checkBoundImage(meta,candidate,{captureDelivery:true,captureNativeScope,diagnose});
 if(safety.status!=="verified-relative-to-premises")return safety;
 const result=evaluateStochasticAuthority(game,candidate,safety,meta.commands);
 if(result.status!=="evaluated")return result;
 return {status:"verified-relative-to-premises",value:result.value,...(captureDelivery?{delivery:safety.delivery}:{}),
   ...(captureNativeScope?{nativeScope:safety.nativeScope}:{})};
}
function buildAuthority(raw){
 const context=prepareAuthority(raw);
 if(context.status!=="checked")return context;
 const all=enumerateCheckedCandidates(context.game.lower);
 if(all.status!=="enumerated")return all;
 let rejected=0, bestMissing=null;
 for(const {image} of all.images){
   const proof=checkAuthorityImage(context,image);
   if(proof.status==="verified-relative-to-premises")
     return {status:"emitted",image,receipt:context.receipt,claimed:proof.value,candidates:all.images.length,guarantee:context.game.runner?
       "checked-runner-"+context.game.runner.progress+"-return-and-worst-case-expectation":
       "sure-support-and-worst-case-expectation"};
   if(proof.status==="stochastic-authority-threshold-failed")rejected++;
   else bestMissing=proof;
 }
 if(bestMissing)return {status:"uncertified-stochastic-authority",check:bestMissing};
 if(all.blocked.length)return {status:"unresolved",blocked:all.blocked};
 return {status:"no-verified-authority-controller",candidates:all.images.length,rejected};
}
function buildChecked(input,{solveTable,quotientContexts=false,worldView}={}){
 if(isStochasticAuthority(input))return solveTable||quotientContexts||worldView?
   {status:"unresolved",holes:[{requires:{sort:"stochastic authority in the requested layout or projection"}}]}:buildAuthority(input);
 if(input.target?.rowSemantics==="admitted-delivery")return buildTable(input,solveTable,quotientContexts,worldView);
 const meta=manifest(input);
 if(meta.status!=="checked")return meta;
 let built, selected;
 try{
   selected=synthesisWorldView(meta,input,worldView);
   if(selected.status!=="checked")return selected;
   built=compileForTarget(selected.input);
 }catch(e){if(e instanceof MissingStateValue||e instanceof TableError)return e.result();throw e;}
 if(built.status!=="emitted")return built;
 const proposed={status:"emitted",image:built.program,reasoning:{...built.reasoning,...(meta.reasoning.traceObligations?{traceObligations:meta.reasoning.traceObligations}:{})},receipt:meta.received,claimed:built.plan.value.map(String),
   ...(built.deferred?{deferred:built.deferred}:{})};
 if(!selected.proof)return proposed;
 // Acceptance consumes the original model and premises, not the quotient
 // or its projected transition tables.
 const checked=checkBoundImage(meta,proposed,{diagnose:true});
 if(checked.status!=="verified-relative-to-premises")
   return {status:"world-view-image-uncertified",verification:checked};
 return {...proposed,worldView:selected.proof};
}
function checkInstalled(raw,candidate,{captureCalls=false,captureProtocol=false,diagnose=false,captureDelivery=false,captureNativeScope=false}={}){
 if(isStochasticAuthority(raw)){
   if(captureCalls||captureProtocol)return {status:"unresolved",requires:"open-call law with environment choice and chance"};
   const context=prepareAuthority(raw);
   if(context.status!=="checked")return context;
   if(JSON.stringify(context.receipt)!==JSON.stringify(candidate?.receipt))return {status:"stale-premises"};
   const proof=checkAuthorityImage(context,candidate.image,{captureDelivery,captureNativeScope,diagnose});
   if(proof.status!=="verified-relative-to-premises")return proof;
   return JSON.stringify(proof.value)===JSON.stringify(candidate.claimed)?proof:{status:"incorrect-claim",actual:proof.value};
 }
 const meta=manifest(raw);if(meta.status!=="checked")return meta;
 return checkBoundImage(meta,candidate,{captureCalls:captureCalls||captureProtocol,captureProtocol,diagnose,captureDelivery,captureNativeScope});
}
function checkBoundImage(meta, candidate, {captureCalls=false,captureProtocol=false,captureCutStates=false,entryPopulation,diagnose=false,captureDelivery=false,captureNativeScope=false,deriveClaim=false,guardedSubset=false}={}){
 const input=meta.input;
 // Do not select a new policy if the installed image cannot be justified.
 if(JSON.stringify(meta.received)!==JSON.stringify(candidate?.receipt))return {status:"stale-premises"};
 const view=composeTarget(input);if(view.status!=="checked")return view;
 const W=view.input.world, Z=entryPopulation??view.input.initial, doc=view.input.doctrine,n=doc.floors.length;
 const ports=prepareTarget(input.target,meta.commands);
 if(ports.status!=="checked")return ports;
 const pure=(z)=>Number.isInteger(z.g)&&z.g>=0&&z.g<n&&typeof z.w==="bigint"&&z.w>=0n;
 const zero=()=>Array(n).fill(0n), image=candidate.image;
 if(!Array.isArray(image?.rows)||!Number.isInteger(image.start)||!Z.length||Z.some(z=>!pure(z)||z.w===0n))return {status:"invalid-evidence"};
 if(Object.hasOwn(ports,"maxRows")&&image.rows.length>ports.maxRows)
   return {status:"target-storage-exceeded",rows:image.rows.length,maxRows:ports.maxRows};
 if(input.target.rowSemantics==="admitted-delivery"){
   if(!Object.hasOwn(ports,"maxRows")||!Object.hasOwn(image.rows,image.start))return {status:"invalid-image"};
   const commandSet=new Set(Object.values(ports.resolved));
   function eventVector(label){
     try {
       const v=JSON.parse(label);
       return Array.isArray(v)&&v.every(x=>typeof x==="string")&&JSON.stringify(v)===label;
     } catch {return false;}
   }
   if(!Array.from(image.rows).every(row=>row&&(
      row.done===true?!Object.hasOwn(row,"port")&&!Object.hasOwn(row,"exits"):
      commandSet.has(row.port)&&row.exits&&typeof row.exits==="object"&&!Array.isArray(row.exits)&&
      Object.entries(row.exits).every(([event,q])=>eventVector(event)&&Number.isInteger(q)&&Object.hasOwn(image.rows,q)))))
      return {status:"invalid-image"};
 }
 let unsatisfied=null, diagnostic=null, cutCount=0;
 const step=(e,row,label)=>({command:e.name,port:row.port,report:label});
 const extend=(trace,e,row,label)=>diagnose||captureProtocol?[...trace,step(e,row,label)]:undefined;
 function remember(trace,classification,reason,detail={}){
   if(diagnose)diagnostic={classification,reason,interpretation:input.interpretation,trace,...detail};
 }
 function matches(e,row){
   if(e.kind==="alternatives")return e.terms.some(t=>matches(t,row));
   if(e.kind==="terminal")return row.done===true;
   return e.kind==="event"&&!row.done&&row.port===ports.resolved[e.name];
 }
 function verify(e,B,pc,depth,trace){
   const row=image.rows[pc];
   if(!row)return null;
   if(e.kind==="terminal"){
     if(row.done!==true)return null;
     const failed=B.find(({state})=>!acceptsTerminal(doc,state));
     if(failed){
       if(diagnose){
         const owed=meta.input.responseRules.filter((_,i)=>failed.state.responseMemory?.[i]===true);
         remember(trace,"admitted-execution",owed.length?"stopped-with-outstanding-response":"terminal-requirement-failed",
           owed.length?{owed}:{});
       }
       return null;
     }
     const value=zero(), calls=[];
     for(const {state,entry,cutStates} of B){
       value[state.g]+=terminalContribution(input.semantics,doc,state);
       if(captureCalls){
         const exported=structuredClone(state);
         if(meta.input.responseRules.length)delete exported.responseMemory;
         calls.push({entry,steps:depth,state:exported,...(captureProtocol?{protocol:trace}:{}),...(captureCutStates?{cutStates}:{})});
       }
     }
     return {value,calls,...(captureDelivery?{delivery:{pc,done:true}}:{}),...(captureNativeScope?{nativeScope:[]}:{})};
   }
   if(e.kind==="alternatives"){
     const failures=[];
     for(const choice of e.terms){
       if(diagnose)diagnostic=null;
       const proof=verify(choice,B,pc,depth,trace);
       if(proof!==null){if(diagnose)diagnostic=null;return proof;}
       if(diagnose&&matches(choice,row))failures.push(diagnostic);
     }
     if(diagnose){
       // A failed parse is not a counterexample to a different parse.
       // Exhibit an execution only when all compatible parses agree.
       diagnostic=failures.length&&failures.every(f=>JSON.stringify(f)===JSON.stringify(failures[0]))?
         failures[0]:null;
     }
     return null;
   }
   if(e.kind!=="event"||row.done||row.port!==ports.resolved[e.name]||!row.exits)return null;
   const cases=new Map();
   for(const {state:z,entry,remaining,cutStates} of B){
     let p;
     try{p=W.ops[e.name](takeEdge(z).state);}catch(error){
       if(error instanceof OpenKernelCase){
         unsatisfied={status:"open-world-case",obligation:{...error.requires,command:e.name}};
         remember(trace,"unjustified","open-world-case",{nextPort:row.port,obligation:unsatisfied.obligation});
         return null;
       }
       if(error instanceof UnjustifiedInteraction){
         unsatisfied={status:"offer-segment-uncertified",obligation:error.requires};
         remember(trace,"unjustified","offer-segment-uncertified",{obligation:error.requires});
         return null;
       }
       throw error;
     }
     if(!Array.isArray(p)||!p.length||p.some(([label,s])=>typeof label!=="string"||!pure(s)||s.g!==z.g))return null;
     if(input.semantics==="weighted"?p.reduce((v,[,s])=>v+s.w,0n)!==z.w:
        input.semantics!=="support"||p.some(([,s])=>s.w!==z.w))return null;
     for(const [label,s] of p){if(s.w===0n)continue;
       const edge=takeEdge(s);
       if(e.cutGuard&&!e.cutGuard.holds(edge.state.x)){
         unsatisfied={status:"cut-violated",assertion:e.cutGuard.assertion,operation:e.name};
         remember(extend(trace,e,row,label),"admitted-execution","cut-requirement-failed",{assertion:e.cutGuard.assertion});
         return null;
       }
       const next=checkEdgeRules(e.obligations,edge.evidence,z,edge.state,remaining);
       if(next.status){
         unsatisfied=next;
         remember(extend(trace,e,row,label),"unjustified",next.status,{obligation:next.obligation});
         return null;
       }
       if(!cases.has(label))cases.set(label,[]);
       if(captureCutStates&&++cutCount>100000)throw Error("checked trace capture budget");
       cases.get(label).push({state:edge.state,entry,remaining:next.remaining,
          ...(captureCutStates?{cutStates:[...cutStates,structuredClone(edge.state.x)]}:{})});
     }
   }
   const procedures=new Map();
   for(const label of cases.keys()){
     const remainder=eventContinuation(e,label);
     if(remainder.status){
       unsatisfied=remainder;
       remember(extend(trace,e,row,label),"unjustified",remainder.status,{obligation:remainder.obligation});
       return null;
     }
     procedures.set(label,remainder.next);
   }
   const validExit=label=>Object.hasOwn(row.exits,label)&&Number.isInteger(row.exits[label]);
   const missingExit=label=>{
     if(!diagnose)return;
     const commands=new Set(), open=[procedures.get(label)];
     let stop=false;
     for(const term of open){
       if(term.kind==="alternatives")open.push(...term.terms);
       else if(term.kind==="terminal")stop=true;
       else if(term.kind==="event")commands.add(term.name);
     }
     remember(extend(trace,e,row,label),"admitted-execution","missing-delivered-branch",
       {requirement:{sort:"authored continuation at delivered report",pc,report:label,
         authored:{stop,commands:[...commands].sort()}}});
   };
   if(!guardedSubset&&input.target.rowSemantics!=="admitted-delivery"&&cases.size!==Object.keys(row.exits).length){
     if(diagnose){
       const missing=[...cases.keys()].find(label=>!validExit(label));
       if(missing!==undefined)missingExit(missing);
     }
     return null;
   }
   let value=zero();const calls=[], frontier=captureDelivery?new Map():null;
   const nativeScope=captureNativeScope?B.map(({state})=>({command:e.name,state:structuredClone(state.x)})):null;
   for(const [label,states] of cases){
     if(!validExit(label)){
       missingExit(label);
       return null;
     }
     const branch=verify(procedures.get(label),states,row.exits[label],depth+1,extend(trace,e,row,label));
     if(branch===null)return null;
     value=value.map((v,i)=>v+branch.value[i]);
     for(const call of branch.calls)calls.push(call);
     if(nativeScope)for(const premise of branch.nativeScope)nativeScope.push(premise);
     if(frontier)frontier.set(label,branch.delivery);
   }
   return {value,calls,...(frontier?{delivery:{pc,next:Object.fromEntries(frontier)}}:{}),...(nativeScope?{nativeScope}:{})};
 }
 let proof;
 try{
   if(meta.reasoning.initialGuard&&!Z.every(z=>meta.reasoning.initialGuard.holds(z.x))){
     remember([],"admitted-execution","initial-requirement-failed",{assertion:meta.reasoning.initialGuard.assertion});
     return {status:"cut-violated",at:"initial",assertion:meta.reasoning.initialGuard.assertion,...(diagnostic?{diagnostic}:{})};
   }
   proof=verify(meta.reasoning.root,Z.map((state,entry)=>({state,entry,remaining:meta.reasoning.budgets??[],
   ...(captureCutStates?{cutStates:[structuredClone(state.x)]}:{})})),image.start,0,diagnose||captureProtocol?[]:undefined);
 }catch(e){
   if(e instanceof MissingDelivery)return {status:"unresolved",holes:[{requires:{
     sort:"target-delivery-law",operation:e.op,raw:e.raw,cut:"command-completion"}}]};
   return e instanceof MissingStateValue||e instanceof UnsupportedObjective?e.result():{status:"invalid-evidence"};
 }
 if(proof===null){
   const detail=diagnostic?{diagnostic}:{};
   if(unsatisfied?.status==="open-world-case"||unsatisfied?.status==="open-authored-branch")return {status:"unresolved",holes:[{requires:unsatisfied.obligation}],...detail};
   if(unsatisfied?.status==="cut-violated")return {...unsatisfied,...detail};
   return unsatisfied?{status:"uncertified",blocked:[unsatisfied],...detail}:{status:"invalid-image",...detail};
 }
 const values=proof.value;
 if(values.some((x,i)=>x<doc.floors[i]))return {status:"threshold-failed",value:values.map(String),...(diagnose?{
   diagnostic:{classification:"aggregate",reason:"score-floor",interpretation:input.interpretation,
     scenarios:values.flatMap((v,i)=>v<doc.floors[i]?[{scenario:i,score:String(v),floor:String(doc.floors[i])}]:[])}
 }: {})};
 if(!deriveClaim&&JSON.stringify(values.map(String))!==JSON.stringify(candidate.claimed))return {status:"incorrect-claim",actual:values.map(String)};
 return {status:"verified-relative-to-premises",value:values.map(String),...(captureCalls?{calls:proof.calls}:{}),
   ...(captureDelivery?{delivery:proof.delivery}:{}),...(captureNativeScope?{nativeScope:proof.nativeScope}:{})};
}
// A continuation is relative to the supplied execution record. Feasibility of
// that record is checked; this is not authentication of a device transcript.
// Only the new specification may vary. World and target are shared premises.

function resumePremises(raw, prior, log, specification, revision){
 if(Object.hasOwn(raw.worldDescription??{},"parameterContext")||Object.hasOwn(raw.target??{},"eventProtocol")||!Array.isArray(log)||typeof revision!=="string"||!revision||
    !["support","weighted"].includes(raw.semantics)||raw.interpretation!=="exact")
   return {status:"outside-continuation-profile"};
 const weighted=raw.semantics==="weighted";
 if(weighted!==Object.hasOwn(specification??{},"conditionalFloors"))
   return {status:"outside-continuation-profile",reason:weighted?
     "weighted continuations require explicit conditional floors":"conditional floors require exact weights"};
 const priorMeta=manifest(raw);
 if(priorMeta.status!=="checked")return priorMeta;
 // This first interface does not revoke or translate earlier running
 // obligations. Sources carrying such obligations cannot be replaced here.
 if(priorMeta.reasoning.initialGuard||priorMeta.input.edgeRules.length||
    priorMeta.input.responseRules.length||Object.hasOwn(specification??{},"responses"))
   return {status:"outside-continuation-profile",reason:"outstanding obligations require an explicit transfer law"};
 const priorCheck=checkBoundImage(priorMeta,prior);
 if(priorCheck.status!=="verified-relative-to-premises")return {status:"invalid-prior-image",verification:priorCheck.status};
 const old=composeTarget(priorMeta.input);
 if(old.status!=="checked")return old;
 const addresses=prepareTarget(priorMeta.input.target,priorMeta.commands);
 if(addresses.status!=="checked")return addresses;
 const nameAt=new Map(Object.entries(addresses.resolved).map(([name,port])=>[port,name]));
 let observed=old.input.initial,pc=prior.image.start;
 for(const item of log){
   const row=prior.image.rows[pc];
   if(!row||row.done||!item||item.port!==row.port||typeof item.report!=="string")
     return {status:"incompatible-prefix"};
   const turn=advance(prior.image,pc,item.report);
   if(turn.status!=="running")return {status:"incompatible-prefix"};
   const op=nameAt.get(item.port);
   let later=[];
   try {
     for(const z of observed){
       // The same command was checked on all states at this image node.
       // Keep exactly the states compatible with the delivered event,
       // including queued reports the running target has not delivered.
       const rows=old.input.world.ops[op](takeEdge(z).state);
       for(const [report,s] of rows)
         if(report===item.report&&s.w!==0n)later.push(takeEdge(s).state);
     }
   } catch {return {status:"invalid-prefix-evidence"};}
   if(!later.length)return {status:"incompatible-prefix"};
   pc=turn.pc;observed=later;
 }
 const conditional=weighted?conditionScore(specification,observed,priorMeta.input.doctrine.floors.length):null;
 if(conditional&&conditional.status!=="checked")return conditional;
 const {source,doctrine,specification:_old,...common}=raw;
 const continuation={...common,specification:conditional?.specification??specification,
   premises:{...raw.premises,mission:revision}};
 const meta=manifest(continuation);
 if(meta.status!=="checked")return meta;
 // An address cannot change its meaning at the handoff, even if only
 // one of the two source procedures mentions each of its names.
 const commonBinding=prepareTarget(priorMeta.input.target,[...new Set([...priorMeta.commands,...meta.commands])]);
 if(commonBinding.status!=="checked")return commonBinding;
 meta.received={...meta.received,continuation:{
   ...(conditional?{conditionalScore:conditional.normalization}:{}),
   receipt:structuredClone(prior.receipt),image:structuredClone(prior.image),
   log:log.map(({port,report})=>({port,report})),
 }};
 return {status:"checked",meta,observed};
}
function buildContinuation(raw,prior,log,specification,revision){
 const resumed=resumePremises(raw,prior,log,specification,revision);
 if(resumed.status!=="checked")return resumed;
 const {meta,observed}=resumed;
 const view=composeTarget(meta.input);
 if(view.status!=="checked")return view;
 let built;
 try{built=compileComposed({...view.input,initial:observed});}
 catch(e){if(e instanceof MissingStateValue||e instanceof TableError)return e.result();throw e;}
 if(built.status!=="emitted")return built;
 return {status:"emitted",image:built.program,reasoning:built.reasoning,receipt:meta.received,
   claimed:built.plan.value.map(String),...(built.deferred?{deferred:built.deferred}:{})};
}
function checkContinuation(raw,prior,log,specification,revision,candidate){
 const resumed=resumePremises(raw,prior,log,specification,revision);
 if(resumed.status!=="checked")return resumed;
 return checkBoundImage(resumed.meta,candidate,{entryPopulation:resumed.observed});
}
function buildTable(raw,solveConstraints,quotientContexts,worldView,retention){
 const {anchorRows,prefix,rowsToRetain,commandNames}=retention??{};
 const meta=manifest(raw,{rows:anchorRows,phase:"revision"});
 if(meta.status!=="checked")return meta;
 const {input}=meta;
 if(input.semantics!=="support"||!["exact","outer"].includes(input.interpretation)||input.target.rowSemantics!=="admitted-delivery")
   return {status:"outside-table-profile"};
 const ports=prepareTarget(input.target,meta.commands);
 if(ports.status!=="checked")return ports;
 if(typeof solveConstraints!=="function")return {
   status:"unresolved",holes:[{requires:{sort:"finite table constraint solver"}}]
 };
 const K=ports.maxRows;
 if(!Number.isSafeInteger(K)||K<1||K>32)return {status:"outside-table-profile",reason:"table bound must be within 1..32"};
 try {
   const selected=synthesisWorldView(meta,raw,worldView);
   if(selected.status!=="checked")return selected;
   const composed=composeTarget(selected.input);
   if(composed.status!=="checked")return composed;
   const graph=compileContexts(composed.input,meta.reasoning,meta.commands,prefix,ports.resolved);
   const reasoningGraph=quotientContexts?coarsenSupportGraph(graph):graph;
   const retained=new Map();
   const byAddress=new Map(reasoningGraph.names.slice(1).map((name,i)=>[ports.resolved[name],i+1]));
   if(rowsToRetain){
     for(const [p,row] of rowsToRetain){
       const action=row.done===true?0:byAddress.get(row.port);
       if(!Number.isSafeInteger(p)||p<0||p>=K||action===undefined||
          row.done!==true&&ports.resolved[commandNames.get(row.port)]!==row.port||
          row.done!==true&&Object.values(row.exits).some(q=>!Number.isSafeInteger(q)||q<0||q>=K))
         return {status:"retained-row-outside-current-target",row:p};
       retained.set(p,{row,action});
     }
   }
   const query=boundedTableQuery(reasoningGraph,K,retained);
   let answer;
   try {answer=solveConstraints(query);} catch {return {status:"no-solver-answer",reason:"solver did not complete"};}
   const metrics={contexts:reasoningGraph.contexts.length,constraints:query.constraints,
     ...(quotientContexts?{originalContexts:graph.contexts.length}:{})};
   if(answer?.status!=="sat"){
     if(answer?.status!=="unsat")return {status:"no-solver-answer",metrics};
     if(graph.holes.length)return {status:"unresolved",holes:graph.holes,metrics};
     if(input.interpretation==="outer"||graph.blockedBounds.length)
       return {status:"uncertified",interpretation:input.interpretation,blocked:graph.blockedBounds,metrics};
     return {status:"no-table-proposed",metrics};
   }
   if(!answer.values||typeof answer.values!=="object")return {status:"uncertified",reason:"missing solver assignment"};
   let image;
   try {image=decodeTable(graph,K,ports,answer.values,retained);}
   catch(e){if(e instanceof OutsideTableProfile)return {status:"uncertified",reason:e.message};throw e;}
   const candidate={image,receipt:meta.received,claimed:input.doctrine.floors.map(()=>"0")};
   const check=anchorRows?checkInstalled(raw,candidate):checkBoundImage(meta,candidate);
   if(check.status!=="verified-relative-to-premises")return {status:"uncertified",check};
   return {status:"emitted",...candidate,metrics,...(graph.holes.length?{deferred:graph.holes}:{}),
     guarantee:"all-admitted-executions",interpretation:input.interpretation,
     ...(selected.proof?{worldView:selected.proof}:{})};
 } catch(e){
   if(e instanceof OutsideTableProfile)return {status:"outside-table-profile",reason:e.message};
   if(e instanceof MissingStateValue||e instanceof TableError)return e.result();
   throw e;
 }
}
// Partial compilation through a frontier of delivered histories.
function buildRetainedPrefix(previous,revised,prior,frontier,solveConstraints){
 let art,cuts;
 try{
   art=structuredClone({image:prior.image,receipt:prior.receipt,claimed:prior.claimed});
   cuts=structuredClone(frontier);
 }catch{return {status:"invalid-retained-table"};}
 if(previous?.target?.rowSemantics!=="admitted-delivery"||revised?.target?.rowSemantics!=="admitted-delivery"||art.image?.start!==0)
   return {status:"outside-prefix-profile"};
 const anchorRows=makeAnchorRows();
 const anchor=manifest(previous,{rows:anchorRows,phase:"anchor"});
 if(anchor.status!=="checked")return {status:"invalid-retained-table",verification:anchor};
 const old=checkBoundImage(anchor,art,{captureDelivery:true});
 if(old.status!=="verified-relative-to-premises")return {status:"invalid-retained-table",verification:old};
 const cut=deriveRetainedPrefix(old.delivery,art.image,cuts);
 if(cut.status!=="derived")return cut;
 const ports=prepareTarget(anchor.input.target,anchor.commands);
 if(ports.status!=="checked")return ports;
 const commandNames=new Map(Object.entries(ports.resolved).map(([command,address])=>[address,command]));
 const result=buildTable(revised,solveConstraints,false,undefined,{
   rowsToRetain:cut.fixed,prefix:cut.root,anchorRows,commandNames});
 if(result.status!=="emitted")
   return result.status==="no-table-proposed"?{...result,status:"no-table-with-retained-prefix"}:result;
 const check=checkInstalled(revised,result,{captureDelivery:true});
 if(check.status!=="verified-relative-to-premises")return {status:"uncertified",check};
 const transported=checkOpenPrefix(check.delivery,cut.root,cut.fixed);
 if(transported.status!=="checked")return transported;
 return {...result,retained:{rows:[...cut.fixed.keys()],reachedCuts:transported.cuts,reusedCommandRows:anchorRows.reuse()}};
}
// A proposer submits only target data. It neither supplies its own premise
// receipt nor gets to assert a score or invoke a native command while checked.
function proposalRecord(x){
 if(!x||typeof x!=="object"||![Object.prototype,null].includes(Object.getPrototypeOf(x)))return null;
 const entries=[];
 for(const k of Reflect.ownKeys(x)){
   const d=Object.getOwnPropertyDescriptor(x,k);
   if(typeof k!=="string"||!d?.enumerable||!Object.hasOwn(d,"value"))return null;
   entries.push([k,d.value]);
 }
 return Object.fromEntries(entries);
}
function proposalImage(supplied,ports){
 const shape=(r,keys)=>r&&Reflect.ownKeys(r).length===keys.length&&keys.every(k=>Object.hasOwn(r,k));
 const src=proposalRecord(supplied);
 if(!shape(src,["start","rows"])||!Array.isArray(src.rows)||
    !Number.isSafeInteger(src.start)||src.start<0||src.start>=src.rows.length)return null;
 const {rows}=src;
 if(Reflect.ownKeys(rows).length!==rows.length+1)return null;
 const admitted=new Set(Object.values(ports.resolved)),result=[];
 for(let i=0;i<rows.length;i++){
   const value=Object.getOwnPropertyDescriptor(rows,String(i));
   const row=value&&Object.hasOwn(value,"value")?proposalRecord(value.value):null;
   if(shape(row,["done"])&&row.done===true){result.push({done:true});continue;}
   if(!shape(row,["port","exits"])||!admitted.has(row.port))return null;
   const exits=proposalRecord(row.exits);
   if(!exits)return null;
   for(const [report,pc] of Object.entries(exits)){
     let v;
     try{v=JSON.parse(report);}catch{return null;}
     if(!Array.isArray(v)||!v.every(s=>typeof s==="string")||JSON.stringify(v)!==report||
        !Number.isSafeInteger(pc)||pc<0||pc>=rows.length)return null;
   }
   result.push({port:row.port,exits});
 }
 return {start:src.start,rows:result};
}
function checkProposedImage(raw,proposal){
 if(isStochasticAuthority(raw)){
   const context=prepareAuthority(raw);
   if(context.status!=="checked")return context;
   const base=checkProposedImage(context.game.lower,proposal);
   if(base.status!=="emitted")return base;
   const proof=checkAuthorityImage(context,base.image,{diagnose:true});
   if(proof.status!=="verified-relative-to-premises")return proof;
   return {status:"emitted",image:base.image,receipt:context.receipt,claimed:proof.value};
 }
 const meta=manifest(raw);
 if(meta.status!=="checked")return meta;
 const ports=prepareTarget(meta.input.target,meta.commands);
 if(ports.status!=="checked")return ports;
 const image=proposalImage(proposal,ports);
 if(!image)return {status:"invalid-proposal",reason:"expected an image using declared target data"};
 const bound={image,receipt:meta.received};
 const checked=checkBoundImage(meta,bound,{deriveClaim:true,diagnose:true});
 if(checked.status==="verified-relative-to-premises")
   return {status:"emitted",...bound,claimed:checked.value};
 if(checked.diagnostic?.reason==="missing-delivered-branch")
   return {status:"proposal-incomplete",
     holes:[{requires:{...checked.diagnostic.requirement,history:checked.diagnostic.trace}}]};
 return checked;
}
// Revalidate before fresh installation, not after a live prefix. The
// admitted-report guard is part of this realization: the unchanged image
// may retain syntactically valid exits for discarded worlds.
function checkWorldRestriction(previous,revised,prior){
 const old=manifest(previous);if(old.status!=="checked")return old;
 const now=manifest(revised);if(now.status!=="checked")return now;
 const a=old.received,b=now.received;
 const refusal=reason=>({status:"not-world-restriction",reason});
 if(!a.worldFamily||!b.worldFamily||a.interpretation!=="exact"||b.interpretation!=="exact")
   return refusal("exact persistent model families required");
 const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const core=meta=>{
   const clone=structuredClone(meta.worldDescription);
   delete clone.parameterContext.admitted;
   return clone;
 };
 if(!equal(core(a),core(b))||!equal(a.source,b.source)||!equal(a.assertion,b.assertion)||
    !equal(a.target,b.target)||!equal(a.transitionObligations,b.transitionObligations)||
    !equal(a.responseObligations,b.responseObligations)||
    !equal(a.worldFamily.authoredFloors,b.worldFamily.authoredFloors)||
    !equal(a.worldFamily.initial,b.worldFamily.initial)||
    Object.keys(a.deps).some(k=>!k.startsWith("world:")&&a.deps[k]!==b.deps[k]))
   return refusal("world law, source, target, or installed premises changed");
 const key=x=>JSON.stringify(Object.entries(x).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const oldBindings=new Set(a.worldFamily.bindings.map(key));
 if(!b.worldFamily.bindings.every(x=>oldBindings.has(key(x))))
   return refusal("revision introduces an unverified model binding");
 let bound;
 try{bound=structuredClone({image:prior.image,receipt:prior.receipt,claimed:prior.claimed});}
 catch{return {status:"invalid-artifact"};}
 const accepted=checkBoundImage(old,bound);
 if(accepted.status!=="verified-relative-to-premises")
   return {status:"prior-image-uncertified",verification:accepted};
 const proposed={image:bound.image,receipt:b};
 const checked=checkBoundImage(now,proposed,{deriveClaim:true,captureDelivery:true,guardedSubset:true,diagnose:true});
 if(checked.status!=="verified-relative-to-premises")
   return {status:"restricted-image-uncertified",verification:checked};
 return {status:"verified-world-restriction",image:bound.image,delivery:checked.delivery,
   value:checked.value,retained:b.worldFamily.bindings.length};
}
// Keep structurally different witnesses even if the standalone score ties.
// A separate target-interface obligation can distinguish those images.
function enumerateCheckedCandidates(raw){
 if(isStochasticAuthority(raw)||Object.hasOwn(raw.target??{},"eventProtocol")||Object.hasOwn(raw.target??{},"maxRows")||Object.hasOwn(raw.target??{},"rowSemantics"))
   return {status:"unresolved",holes:[{requires:{sort:"candidate enumeration for this target layout"}}]};
 try{
   const meta=manifest(raw);if(meta.status!=="checked")return meta;
   const native=composeTarget(meta.input);if(native.status!=="checked")return native;
   const {world,initial,doctrine,semantics}=native.input;
   const binding=prepareTarget(meta.input.target,meta.commands);
   if(binding.status!=="checked")return binding;
   const {front,blocked}=solve(world,meta.reasoning,initial,doctrine,semantics,{preserveWitnesses:true});
   return {status:"enumerated",blocked,images:front.filter(plan=>plan.value.every((v,i)=>v>=doctrine.floors[i]))
      .map(plan=>({image:emit(plan.tree,binding),receipt:structuredClone(meta.received),claimed:plan.value.map(String)}))};
 }catch(e){
   if(e instanceof MissingDelivery)return {status:"unresolved",holes:[{requires:{
      sort:"target-delivery-law",operation:e.op,raw:e.raw,cut:"command-completion"}}]};
   if(e instanceof MissingStateValue||e instanceof TableError||e instanceof UnsupportedObjective)return e.result();
   throw e;
 }
}
// Comparison of a causal native policy with a previously accepted reference
// language. Neither the old proof path nor its cursor is an input to execution.
const causalProfile=raw=>raw&&raw.specification&&inputIsClosedOfferWorld(raw)&&raw.semantics==="support"&&
 raw.interpretation==="exact"&&!Object.hasOwn(raw.worldDescription,"kind")&&
 !Object.hasOwn(raw.worldDescription,"parameterContext")&&
 !["eventProtocol","flowInterface","rowSemantics","maxRows"].some(k=>Object.hasOwn(raw.target??{},k));
const causalUnavailable=reason=>({status:"causal-transport-unresolved",reason});
const captureCausalPaths=(meta,artifact)=>checkBoundImage(meta,artifact,{
 captureCalls:true,captureProtocol:true,captureCutStates:true
});
function prepareCausal(referenceInput,referenceImage,nativeInput,comparison){
 if(!causalProfile(referenceInput)||!causalProfile(nativeInput))
   return causalUnavailable("closed exact finite support command targets required");
 const reference=manifest(referenceInput),native=manifest(nativeInput);
 if(reference.status!=="checked"||native.status!=="checked")
   return {status:"causal-transport-unresolved",reference:reference.status,native:native.status};
 const alphabet=decodeComparison(structuredClone(comparison),
   {commands:reference.commands,fields:reference.input.world.stateFields},
   {commands:native.commands,fields:native.input.world.stateFields});
 if(alphabet.status!=="checked-causal-alphabet")return alphabet;
 const proof=captureCausalPaths(reference,referenceImage);
 if(proof.status!=="verified-relative-to-premises")
   return {status:"causal-reference-not-accepted",verification:proof.status};
 return {status:"prepared",native,reference,proof,alphabet};
}
// The audit follows the independently verified concrete native paths and
// compares whole words, not candidate search's incremental cursors.
function checkPreparedCausal(ctx,candidate){
 const {native,reference,proof,alphabet}=ctx;
 const verified=captureCausalPaths(native,candidate);
 if(verified.status!=="verified-relative-to-premises")
   return {status:"causal-native-not-accepted",verification:verified.status};
 function word(initial,call,start,letter){
   const {entry,protocol,cutStates,state}=call;
   if(!Array.isArray(state.pending)||state.pending.length)throw Error("settled comparison boundary required");
   return JSON.stringify([
     start({g:initial[entry].g,x:cutStates[0]}),
     protocol.map(({command,report},i)=>letter(command,report,{x:cutStates[i+1]}))
   ]);
 }
 const prior=new Set(proof.calls.map(path=>word(reference.input.initial,path,alphabet.referenceRoot,alphabet.referenceLetter)));
 for(const path of verified.calls){
   if(!prior.has(word(native.input.initial,path,alphabet.nativeRoot,alphabet.nativeLetter)))
     return {status:"causal-prefix-comparison-failed",entry:path.entry,steps:path.steps};
 }
 return {status:"verified-causal-transport",checkedPaths:verified.calls.length,referenceWords:prior.size};
}
function checkCausalTransport(referenceInput,referenceImage,nativeInput,nativeImage,comparison){
 try{
   const ctx=prepareCausal(referenceInput,referenceImage,nativeInput,comparison);
   return ctx.status==="prepared"?checkPreparedCausal(ctx,nativeImage):ctx;
 }catch(e){return causalUnavailable(e.message);}
}
function buildCausalTransport(referenceInput,referenceImage,nativeInput,comparison){
 try{
   const ctx=prepareCausal(referenceInput,referenceImage,nativeInput,comparison);
   if(ctx.status!=="prepared")return ctx;
   const {reference,native,proof,alphabet}=ctx;
   const cursor=deriveReferenceCursor(reference.input.initial,proof.calls,alphabet);
   const composed=composeTarget(native.input);
   if(composed.status!=="checked")return composed;
   const near=composed.input, shadow=Symbol("checked reference prefix");
   const initial=near.initial.map(z=>({...z,[shadow]:cursor.start(z)}));
   const {doctrine}=near, ops=Object.fromEntries(Object.entries(near.world.ops).map(([op,k])=>[op,z=>{
     // Do not pass reference proof memory into a native implementation.
     const {[shadow]:prefix,...nativeState}=z;
     const image=k(nativeState);
     return Array.isArray(image)?image.map(([report,next])=>
       [report,{...next,[shadow]:cursor.advance(prefix,op,report,next)}]):image;
   }]));
   const problem={...near,initial,world:{ops},doctrine:{...doctrine,
     acceptAtom:z=>cursor.canReturn(z[shadow],z)&&(!doctrine.acceptAtom||doctrine.acceptAtom(z))}};
   const made=compileComposed(problem);
   if(made.status!=="emitted")
     return {status:"causal-transport-not-built",reason:made.status};
   const artifact={image:made.program,receipt:native.received,claimed:made.plan.value.map(String)};
   const checked=checkPreparedCausal(ctx,artifact);
   return checked.status==="verified-causal-transport"?
     {status:"emitted-causal-transport",artifact,checked,referenceNodes:cursor.nodes}:checked;
 }catch(e){return causalUnavailable(e.message);}
}

export {buildCausalTransport,checkCausalTransport,buildChecked,buildRetainedPrefix,checkInstalled,buildContinuation,checkContinuation,checkProposedImage,checkWorldRestriction,enumerateCheckedCandidates};

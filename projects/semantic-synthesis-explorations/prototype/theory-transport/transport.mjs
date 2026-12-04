import {createHash} from 'node:crypto';
import {deriveRationalReduct,proveRationalReduct,checkRationalReduct} from './rational-reduct.mjs';
import {deriveStochasticReduct,proveStochasticReduct,checkStochasticReduct} from './stochastic-reduct.mjs';
import {synthesizeRationalFeedback} from '../rational-feedback-synthesis.mjs';
import {deriveRationalCertificate,checkRationalCertificate} from '../rational-feedback-verifier.mjs';
import {installRationalFeedback} from '../rational-feedback-stream.mjs';
import {buildChecked,checkProposedImage,checkInstalled} from '../verify-installed.mjs';
import {installStream} from '../installed-stream.mjs';
const need=(p,s)=>{if(!p)throw Error(s);};
// Type-tagged exact encoding: BigInt weights are not conflated with strings.
function stable(x){
 if(x===null)return ['null'];
 if(Array.isArray(x)){need(Object.keys(x).length===x.length&&Array.from({length:x.length},(_,i)=>Object.hasOwn(x,i)).every(Boolean),'nonportable array');return ['array',x.map(stable)];}
 if(typeof x==='object'){need(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null,'nonportable object');return ['object',Object.keys(x).sort().map(k=>[k,stable(x[k])])];}
 need(['boolean','number','string','bigint'].includes(typeof x),'nonportable presentation');
 if(typeof x==='number')need(Number.isFinite(x)&&!Object.is(x,-0),'nonportable number');
 return [typeof x,String(x)];
}
const digest=x=>createHash('sha256').update(JSON.stringify(stable(x))).digest('hex');
const RAT='rational-relations/v1',STO='finite-adversarial-kernels/v1';
function theory(source){if(source?.kind==='rational-feedback')return RAT;if(source?.worldDescription?.kind==='stochastic-authority')return STO;throw Error('no checked interpretation for this theory presentation');}
const signatures={
 [RAT]:{lawConstructor:'rational-existential-image/universal-assertion/v1',derive:deriveRationalReduct,prove:proveRationalReduct,check:checkRationalReduct},
 [STO]:{lawConstructor:'joint-pushforward/adversarial-fibre-union/v1',derive:deriveStochasticReduct,prove:proveStochasticReduct,check:checkStochasticReduct}
};
function descriptor(source,kept,target){const t=theory(source);return {
 format:'checked-theory-reduct/v1',sourceTheory:t,targetTheory:t,lawConstructor:signatures[t].lawConstructor,
 source:digest(source),target:digest(target),stateMap:{kind:'coordinate-reduct',retained:structuredClone(kept)},
 interfaceMap:{kind:'identity-causal-interface',source:digest(source.target),target:digest(target.target)},
 assertionMap:'certified-pullback-implication',direction:'positive-realization-only'
};}
function deriveTheoryReduct(source,kept){
 try{const impl=signatures[theory(source)],target=impl.derive(source,kept),proof=impl.prove(source,target,kept);
 if(proof.status==='transport-residual')return proof;
 const artifact={manifest:descriptor(source,kept,target),presentation:target,proof};
 const check=checkTheoryReduct(source,artifact);return check.status==='checked-theory-edge'?{status:'derived-theory-edge',artifact,check}:check;
 }catch(e){return {status:'transport-residual',requires:'theory-reduct-construction',reason:e.message};}
}
function checkTheoryReduct(source,artifact){
 try{const {manifest:m,presentation,proof}=artifact;need(m?.format==='checked-theory-reduct/v1','unknown manifest');
 const expected=descriptor(source,m.stateMap?.retained,presentation);need(digest(m)===digest(expected),'manifest, scope, constructor, or interface mismatch');
 need(theory(presentation)===m.targetTheory,'target interpretation differs');
 return signatures[m.sourceTheory].check(source,presentation,m.stateMap.retained,proof);
 }catch(e){return {status:'rejected-theory-edge',reason:e.message};}
}
function initialNames(source){return theory(source)===RAT?Array.from({length:source.world.state},(_,i)=>i):Object.keys(source.worldDescription.plant.cells);}
function composeTheoryChain(source,edges){
 try{need(Array.isArray(edges)&&edges.length>0&&edges.length<=16,'nonempty bounded chain required');let current=source,retained=initialNames(source);const checks=[];
 for(const edge of edges){const check=checkTheoryReduct(current,edge);need(check.status==='checked-theory-edge',check.reason??'unverified edge');checks.push(check);
 const chosen=edge.manifest.stateMap.retained;retained=theory(source)===RAT?chosen.map(i=>retained[i]):chosen.slice();current=edge.presentation;}
 return {status:'checked-theory-chain',source:digest(source),target:digest(current),interface:digest(source.target),retained,checks,presentation:current};
 }catch(e){return {status:'rejected-theory-chain',reason:e.message};}
}
function synthesizeNative(source){return theory(source)===RAT?synthesizeRationalFeedback(source):buildChecked(source);}
function nativeAcceptance(source,image){
 if(theory(source)===RAT){const certificate=deriveRationalCertificate(source,image);if(certificate.status!=='rational-certificate')return certificate;
 const check=checkRationalCertificate(source,image,certificate);return check.status==='verified-rational-image'?{status:'emitted-rational-controller',image,certificate}:check;}
 return checkProposedImage(source,image);
}
function verifyNative(source,candidate){return theory(source)===RAT?checkRationalCertificate(source,candidate.image,candidate.certificate):checkInstalled(source,candidate);}
function success(theoryName,status){return theoryName===RAT?status==='emitted-rational-controller':status==='emitted';}
function checked(theoryName,status){return theoryName===RAT?status==='verified-rational-image':status==='verified-relative-to-premises';}
function synthesizeThroughTheory(source,edges){
 const chain=composeTheoryChain(source,edges);if(chain.status!=='checked-theory-chain')return chain;
 const t=theory(source),made=synthesizeNative(chain.presentation);
 if(!success(t,made.status))return {status:'unresolved-after-theory-transport',nativeNonexistence:false,translatedResult:made};
 const original=nativeAcceptance(source,made.image);
 if(!success(t,original.status))return {status:'native-realization-not-certified',translated:made,native:original,nativeNonexistence:false};
 const artifact={format:'theory-transported-controller/v1',source:digest(source),edges:structuredClone(edges),translated:made,native:original};
 const check=checkTransportedController(source,artifact);return check.status==='checked-transported-controller'?{status:'emitted-transported-controller',artifact,check}:check;
}
function checkTransportedController(source,artifact){
 try{need(artifact?.format==='theory-transported-controller/v1'&&artifact.source===digest(source),'controller source scope differs');
 const chain=composeTheoryChain(source,artifact.edges);need(chain.status==='checked-theory-chain',chain.reason??'invalid chain');
 need(digest(artifact.translated.image)===digest(artifact.native.image),'identity realization changed executable');
 const t=theory(source),abstractCheck=verifyNative(chain.presentation,artifact.translated),nativeCheck=verifyNative(source,artifact.native);
 need(checked(t,abstractCheck.status),'translated controller proof rejected');need(checked(t,nativeCheck.status),'original controller proof rejected');
 return {status:'checked-transported-controller',scope:'original-presented-world-and-specification',chain,native:nativeCheck};
 }catch(e){return {status:'rejected-transported-controller',reason:e.message};}
}
function installTransportedController(source,artifact){const c=checkTransportedController(source,artifact);if(c.status!=='checked-transported-controller')return c;
 return theory(source)===RAT?installRationalFeedback(source,artifact.native):installStream(source,artifact.native);}
export {digest,deriveTheoryReduct,checkTheoryReduct,composeTheoryChain,synthesizeThroughTheory,checkTransportedController,installTransportedController};

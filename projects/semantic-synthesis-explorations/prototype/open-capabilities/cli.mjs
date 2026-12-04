import {readFileSync} from 'node:fs';
import {synthesizeProvider,certifyProvider,checkProvider,compileClient,checkClient,checkCapabilityAssembly,installCapabilityAssembly} from './capability.mjs';
// UTF-8 JSON input on stdin; artifacts and reports on stdout. No repository,
// driver or world source is rewritten by this standalone integration entry.
let result;
try {
 const x=JSON.parse(readFileSync(0,'utf8'));
 switch(process.argv[2]){
  case 'provider':result=synthesizeProvider(x);break;
  case 'certify-provider':result=certifyProvider(x.source,x.program);break;
  case 'check-provider':result=checkProvider(x.source,x.provider);break;
  case 'client':result=compileClient(x.boundary,x.request);break;
  case 'check-client':result=checkClient(x.boundary,x.client);break;
  case 'assembly-check':result=checkCapabilityAssembly(x.source,x.provider,x.client);break;
  case 'run':{
   const runtime=installCapabilityAssembly(x.source,x.provider,x.client);
   if(runtime.status!=='ready'){result=runtime;break;}
   const transcript=[runtime.initialize(x.trace.initial)];
   for(const step of x.trace.steps){
     const issued=runtime.begin(step.kind,step.name);transcript.push(issued);
     if(!['command','awaiting-event-delivery'].includes(issued.status))break;
     transcript.push(runtime.receive(step.delivered));
   }
   result={status:'capability-run',current:runtime.current(),transcript};break;
  }
  default:result={status:'unsupported-capability-command',commands:['provider','certify-provider','check-provider','client','check-client','assembly-check','run']};
 }
}catch(e){result={status:'capability-input-error',reason:e.message};}
console.log(JSON.stringify(result));

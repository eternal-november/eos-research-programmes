// Probe or run the optional production mode on an already emitted
// ORIGINAL job/image pair; this creates neither a plant nor a fixture.
import {readFileSync} from 'node:fs';
import {prepareOriginalTemporalWire,checkWithTemporalKernel,runWithTemporalKernel} from './gate.mjs';

const [act,kind,jobFile,imageFile]=process.argv.slice(2);
if(!['emit-wire','check','run'].includes(act)||!['race','arrangement'].includes(kind)||!jobFile||!imageFile){
  console.error('usage: node check.mjs emit-wire|check|run race|arrangement JOB.json ARTIFACT.json');
  process.exitCode=2;
}else{
  try{
    const job=JSON.parse(readFileSync(jobFile,'utf8')),artifact=JSON.parse(readFileSync(imageFile,'utf8'));
    if(act==='emit-wire'){
      const a=prepareOriginalTemporalWire(kind,job,artifact);
      if(a.status==='prepared-original-kernel-tapes')process.stdout.write(a.wire);
      else{console.error(JSON.stringify(a));process.exitCode=1;}
    }else{
      const r=(act==='check'?checkWithTemporalKernel:runWithTemporalKernel)(kind,job,artifact);
      console.log(JSON.stringify(r)); // Raw BigInt tapes never leave the host here.
      if(!['kernel-temporal-verified','native-temporal-completed','original-arrangement-settled'].includes(r.status))
        process.exitCode=1;
    }
  }catch(e){console.error(e.message);process.exitCode=2;}
}

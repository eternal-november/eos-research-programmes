import assert from 'node:assert/strict';
import {digest} from './transport.mjs';
import {proposeAmalgamation,checkAmalgamation} from './amalgamation.mjs';
// Class-level marginal obstruction: every adjacent pair in a cycle is
// anticorrelated. The singleton reducts all agree. Odd cycles have no joint
// expansion, even cycles do. The claim is not about a modeled application.
for(const n of [3,4,5]){
 const cells=Object.fromEntries(Array.from({length:n},(_,i)=>['b'+i,[false,true]]));
 const faces=Array.from({length:n},(_,i)=>({coordinates:['b'+i,'b'+((i+1)%n)],weights:[{values:[false,true],mass:'1/2'},{values:[true,false],mass:'1/2'}]}));
 const p={cells,faces},out=proposeAmalgamation(p),checked=checkAmalgamation(p,out);
 assert.equal(checked.status,n%2?'checked-no-amalgamation':'checked-compatible-expansion',JSON.stringify(out));
 if(n%2){const bad=structuredClone(out);bad.contradiction[0][1]='-1';assert.equal(checkAmalgamation(p,bad).status,'rejected-amalgamation');}
 else assert.equal(checked.residual,'actual-coupling-still-unspecified');
}
// Same reduct does not make expansions interchangeable: both following
// joint models restrict to the same fair singletons, while equality of the
// two retained outputs has probability respectively one and zero.
const p={cells:{a:[false,true],b:[false,true]},faces:['a','b'].map(k=>({coordinates:[k],weights:[{values:[false],mass:'1/2'},{values:[true],mass:'1/2'}]}))};
for(const weights of [['1/2','0','0','1/2'],['0','1/2','1/2','0']]){
 const w={status:'compatible-expansion-candidate',presentation:digest(p),weights};
 assert.equal(checkAmalgamation(p,w).status,'checked-compatible-expansion');
}
console.log(JSON.stringify({status:'passed',checks:'joint extension witnesses, exact non-amalgamation certificates, same-reduct inequivalence; no invented physical coupling'}));

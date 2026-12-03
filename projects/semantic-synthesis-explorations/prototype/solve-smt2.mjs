import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";

const bridge=fileURLToPath(new URL("./solve-smt2.py",import.meta.url));

function solveSMTTable(query){
 const r=spawnSync("python3",[bridge],{input:JSON.stringify(query),encoding:"utf8",timeout:60000,maxBuffer:2**20});
 if(r.status!==0)return {status:"solver-error"};
 return JSON.parse(r.stdout);
}

export {solveSMTTable};

import {readFileSync} from "node:fs";
import {compileHybrid} from "./compiler.mjs";
import {runHybrid,verifyHybrid} from "./native.mjs";

const read=path=>JSON.parse(readFileSync(path,"utf8"));
const [mode,j,i,s,...rest]=process.argv.slice(2);
let result;
try {
  if(rest.length||!j||!["compile","check","run"].includes(mode)||
    (mode==="compile"&&i!==undefined)||(mode!=="compile"&&!i)||(mode==="check"&&s!==undefined))
    throw new TypeError("usage: cli.mjs compile JOB | check JOB IMAGE | run JOB IMAGE [CHOICES_JSON]");
  const job=read(j);
  result=mode==="compile"?compileHybrid(job):mode==="check"?verifyHybrid(job,read(i)):
    runHybrid(job,read(i),{schedule:s===undefined?[]:JSON.parse(s)});
} catch(e) {
  if(e instanceof SyntaxError||e instanceof TypeError||e?.code==="ENOENT")result={status:"invalid-input",reason:e.message};
  else throw e;
}
// Compile's output is the image itself on success so the byte file can be sent
// unchanged to independent verification/dispatch.
console.log(JSON.stringify(mode==="compile"&&result.status==="compiled"?result.image:result,null,2));
if(!["compiled","verified","completed"].includes(result.status))process.exitCode=1;

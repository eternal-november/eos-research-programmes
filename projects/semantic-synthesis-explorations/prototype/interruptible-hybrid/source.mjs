// Authored source, exact rationals, and stable controller keys shared by the two
// consumers. No race construction or transition verification lives here.
import { createHash } from "node:crypto";

export class Unsupported extends Error {}
export class Budget extends Error {}
const bad = message => { throw new TypeError(message); };
const pairs = x => Object.entries(x);
const has = (x,k) => Object.hasOwn(x,k);
const isObject = x => x !== null && !Array.isArray(x) &&
  (Object.getPrototypeOf(x) === Object.prototype || Object.getPrototypeOf(x) === null);
const object = (x,keys,at) => {
  if (!isObject(x) || Object.keys(x).sort().join("\0") !== keys.slice().sort().join("\0")) bad(at + ": bad fields");
  return x;
};
const mapping = (x,parse,at) => {
  if (!isObject(x)) bad(at + ": expected map");
  return Object.fromEntries(pairs(x).map(([k,v])=>[name(k,at),parse(v,at+"."+k)]));
};
const array = (x,parse,at,min=0) => {
  if (!Array.isArray(x) || x.length < min || Object.keys(x).length !== x.length) bad(at+": expected dense array");
  return x.map((v,i)=>parse(v,at+"["+i+"]"));
};
function name(x,at) {
  if (typeof x!=="string" || !/^[A-Za-z][A-Za-z0-9._-]{0,63}$/.test(x) ||
    ["constructor","prototype"].includes(x)) bad(at+": bad name");
  return x;
}
const integer = (x,at) => {
  if (!Number.isSafeInteger(x) || x < 0) bad(at+": expected nonnegative safe integer");
  return x;
};
const unique = (x,at) => {
  if (new Set(x).size !== x.length) bad(at+": duplicate");
  return x;
};

function gcd(n,d) { n=n<0n?-n:n; while (d) [n,d]=[d,n%d]; return n; }
export function rat(n,d=1n) {
  if (d===0n) bad("division by zero");
  if (d<0n) { n=-n; d=-d; }
  const g=gcd(n,d);
  return [n/g,d/g];
}
export const zero = rat(0n);
export const cmp = (a,b) => {const x=a[0]*b[1]-b[0]*a[1]; return x<0n?-1:x>0n?1:0;};
export const add = (a,b) => rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
export const sub = (a,b) => rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
export const mul = (a,b) => rat(a[0]*b[0],a[1]*b[1]);
export const div = (a,b) => rat(a[0]*b[1],a[1]*b[0]);
export const floor = x => x[0]/x[1] - (x[0]<0n && x[0]%x[1] ? 1n : 0n);
export const show = x => x[1]===1n ? String(x[0]) : x[0]+"/"+x[1];
export const parse = (x,at="rational") => {
  if (typeof x!=="string" || !/^-?(?:0|[1-9][0-9]*)(?:\/[1-9][0-9]*)?$/.test(x)) bad(at+": expected exact rational string");
  const [n,d="1"]=x.split("/");
  return rat(BigInt(n),BigInt(d));
};
const nonnegative = (x,at) => {
  const v=parse(x,at); if(cmp(v,zero)<0) bad(at+": negative delay"); return v;
};
const positive = (x,at) => {
  const v=parse(x,at); if(cmp(v,zero)<=0) bad(at+": expected positive duration"); return v;
};
export const dot = (a,x) => a.reduce((s,v,i)=>add(s,mul(v,x[i])),zero);
export const flow = (x,v,dt) => x.map((u,i)=>add(u,mul(v[i],dt)));
export const reset = (r,x) => r===null?x:r.rows.map((a,i)=>add(dot(a,x),r.bias[i]));
export const satisfies = (tests,x) => tests.every(({a,b})=>cmp(dot(a,x),b)>=0);

const categories=["guard","fire","commit","deliver"];
export const FORMAT="interruptible-affine-race-v0";
const nullableName = (x,at) => x===null ? null : name(x,at);
export function source(authored) {
  const j=object(authored,["format","plant","target","specification"],"job");
  if (j.format!==FORMAT) throw new Unsupported("unsupported world/target law: "+String(j.format));
  const plant=object(j.plant,["initial","modes","operations"],"plant");
  const tar=object(j.target,["arm","dispatch","delays","operations","reportRoutes","alarmReport","orders","clock"],"target");
  const spec=object(j.specification,["deadline","invariant","goal"],"specification");
  if (!Array.isArray(plant.initial) || !Array.isArray(plant.initial[0]?.x) || !plant.initial[0].x.length)
    bad("plant.initial: expected initial state and positive dimension");
  const dims=plant.initial[0].x.length;
  const vector=(x,at)=>{
    const v=array(x,parse,at);
    if(v.length!==dims) bad(at+": wrong dimension");
    return v;
  };
  const halfspace=(h,at)=>{
    object(h,["a","b"],at); return {a:vector(h.a,at+".a"),b:parse(h.b,at+".b")};
  };
  const resetMap=(r,at)=>{
    if (r===null) return null;
    object(r,["rows","bias"],at);
    const rows=array(r.rows,vector,at+".rows");
    if (rows.length!==dims) bad(at+": wrong matrix dimension");
    return {rows,bias:vector(r.bias,at+".bias")};
  };
  const edge=(e,at)=>{
    object(e,["a","b","dwell","to","reset","report"],at);
    return {a:vector(e.a,at+".a"),b:parse(e.b,at+".b"),dwell:nonnegative(e.dwell,at+".dwell"),
      to:name(e.to,at+".to"),r:resetMap(e.reset,at+".reset"),report:nullableName(e.report,at+".report")};
  };
  const modes=mapping(plant.modes,(m,at)=>{
    object(m,["velocity","instantRank","edges"],at);
    return {v:vector(m.velocity,at+".velocity"),rank:integer(m.instantRank,at+".instantRank"),
      edges:array(m.edges,edge,at+".edges")};
  },"plant.modes");
  const modeRef=(m,at)=>{
    if (!has(modes,name(m,at))) bad(at+": unknown mode "+m);
    return m;
  };
  const routes=mapping(tar.reportRoutes,(ds,at)=>
    array(ds,(d,k)=>d===null?null:nonnegative(d,k),at,1),"target.reportRoutes");
  function reportRef(r,at) {
    if (r!==null && !has(routes,name(r,at))) bad(at+": undeclared report route "+r);
    return r;
  }
  for(const [q,m] of pairs(modes)) for(const e of m.edges) {
    modeRef(e.to,"guard.to");reportRef(e.report,"guard.report");
    if (cmp(e.dwell,zero)===0 && modes[e.to].rank>=m.rank)
      throw new Unsupported("zero-dwell guard from "+q+" does not decrease instantaneous rank");
  }
  const operations=mapping(plant.operations,(o,at)=>{
    object(o,["from","require","to","reset","report"],at);
    return {from:unique(array(o.from,modeRef,at+".from",1),at+".from"),
      require:array(o.require,halfspace,at+".require"),to:modeRef(o.to,at+".to"),
      r:resetMap(o.reset,at+".reset"),report:reportRef(o.report,at+".report")};
  },"plant.operations");
  const opRef=(o,at)=>{
    if (!has(operations,name(o,at))) bad(at+": unknown operation "+o);
    return o;
  };
  const arm=unique(array(tar.arm,opRef,"target.arm"),"target.arm");
  const dispatch=unique(array(tar.dispatch,opRef,"target.dispatch"),"target.dispatch");
  const latencies=mapping(tar.operations,(ds,at)=>array(ds,positive,at,1),"target.operations");
  if (JSON.stringify(Object.keys(latencies).sort())!==JSON.stringify(Object.keys(operations).sort()))
    bad("target.operations: require exact operation latency table");
  const delays=array(tar.delays,positive,"target.delays");
  unique(delays.map(show),"target.delays");
  if (arm.length!==0 && delays.length===0) bad("target.delays: no timer delay for an armable operation");
  const orders=array(tar.orders,(xs,at)=>{
    const a=array(xs,(x,k)=>name(x,k),at);
    if (JSON.stringify(a.slice().sort())!==JSON.stringify(categories.slice().sort())) bad(at+": not a complete event order");
    return a;
  },"target.orders",1);
  unique(orders.map(x=>JSON.stringify(x)),"target.orders");
  const clock=tar.clock==="exact" || tar.clock==="none" ? tar.clock : positive(tar.clock,"target.clock");
  const goal=object(spec.goal,["modes","predicates"],"specification.goal");
  const initial=array(plant.initial,(s,at)=>{
    object(s,["mode","x"],at);return {mode:modeRef(s.mode,at+".mode"),x:vector(s.x,at+".x")};
  },"plant.initial",1);
  const actions=[
    ["wait"],["finish"],["cancel"],
    ...dispatch.map(op=>["dispatch",op]),
    ...arm.flatMap(op=>delays.map(d=>["arm",op,show(d)])),
  ];
  return {modes,operations,initial,actions,latencies,routes,orders,clock,
    alarmReport:reportRef(tar.alarmReport,"target.alarmReport"),
    deadline:positive(spec.deadline,"specification.deadline"),
    invariant:array(spec.invariant,halfspace,"specification.invariant"),
    goalModes:unique(array(goal.modes,modeRef,"specification.goal.modes",1),"specification.goal.modes"),
    goalPredicates:array(goal.predicates,halfspace,"specification.goal.predicates")};
}
export function observation(j,label,t) {
  // The view contains only a delivered packet and the clock the target delivers
  // at that wake. No inferred mode, occurrence time, or silent event index.
  const stamp=j.clock==="none"?null:j.clock==="exact"?show(t):String(floor(div(t,j.clock)));
  return JSON.stringify(["report",label,stamp]);
}
export function stable(x) {
  if (typeof x==="bigint") return JSON.stringify(String(x));
  if (x===null || typeof x==="string" || typeof x==="boolean") return JSON.stringify(x);
  if (typeof x==="number" && Number.isSafeInteger(x)) return JSON.stringify(x);
  if (Array.isArray(x) && Object.keys(x).length===x.length) return "["+x.map(stable).join(",")+"]";
  if (isObject(x)) return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  bad("not exact serializable data");
}
export const digest=x=>createHash("sha256").update(stable(x)).digest("hex");
export function counted(limit) {
  if (!Number.isSafeInteger(limit) || limit<1) bad("invalid analysis budget");
  let n=0;
  return {tick:()=>{if(++n>limit)throw new Budget("analysis budget exhausted");},get size(){return n;}};
}

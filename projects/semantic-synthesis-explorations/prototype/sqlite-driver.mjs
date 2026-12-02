
import { DatabaseSync } from "node:sqlite";

function openSQLite(path, {disconnect="none",transactional=true}={}){
 let db=new DatabaseSync(path), readConnection=new DatabaseSync(path), open=false, seenCommit=false;
 db.exec("CREATE TABLE stock (id INTEGER PRIMARY KEY,free INTEGER NOT NULL); INSERT INTO stock VALUES (1,2); CREATE TABLE order_log (key TEXT PRIMARY KEY);");
 const durable=()=>readConnection.prepare("SELECT (2-free) AS used,(SELECT count(*) FROM order_log WHERE key='R') AS mark FROM stock WHERE id=1").get();
 const operations={
  "sqlite:begin":()=>{
    if(open)throw Error("nested transaction");
    if(transactional)db.exec("BEGIN IMMEDIATE");
    open=true;return "ok";
  },
  "sqlite:reserve":()=>{
    if(!open)throw Error("write outside declared operation");
    db.exec("UPDATE stock SET free=free-1 WHERE id=1");
    return "ok";
  },
  "sqlite:record":()=>{
    if(!open)throw Error("write outside declared operation");
    db.exec("INSERT OR IGNORE INTO order_log VALUES ('R')");
    return "ok";
  },
  "sqlite:commit":()=>{
    if(!open)throw Error("no open transaction");
    const fault=!seenCommit&&disconnect!=="none";
    seenCommit=true;
    if(transactional&&!(fault&&disconnect==="before"))db.exec("COMMIT");
    if(fault){db.close();db=new DatabaseSync(path);}
    open=false;return fault?"uncertain":"ok";
  },
  "sqlite:inspect":()=>durable().mark?"recorded":"absent"
 };
 return {
  perform(port){if(!Object.hasOwn(operations,port))throw Error("unknown target command");return operations[port]();},
  durable,
  open:()=>open,
  close(){db.close();readConnection.close();}
 };
}
export {openSQLite};

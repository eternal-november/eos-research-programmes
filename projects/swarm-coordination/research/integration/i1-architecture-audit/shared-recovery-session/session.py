"""Durable observed prefix for one prepared image; no execution callbacks."""
import json
import sqlite3

class Session:
    def __init__(self,path,spawn):
        self.file=path
        self.spawn=spawn
        self.child=spawn()
        self.heard=0
        self.restarts=0
        with sqlite3.connect(path) as c:
            c.executescript("""
              create table accepted(n integer primary key, ask text, response text);
              create table pending(digest text, cut int, action text, key text primary key);
              create table resolved(key text primary key, receipt text);
            """)

    def exchange(self,command):
        self.child.stdin.write(json.dumps(command)+"\n")
        self.child.stdin.flush()
        return json.loads(self.child.stdout.readline())

    def rpc(self,command):
        if command[0]=="observe":
            with sqlite3.connect(self.file) as c:
                if c.execute("select 1 from pending").fetchone():
                    return ["refused","unresolved occurrence"]
        response=self.exchange(command)
        if response[0] in ("ready","accepted"):
            with sqlite3.connect(self.file) as c:
                c.execute("insert into accepted values(?,?,?)",
                          (self.heard,json.dumps(command),json.dumps(response)))
            self.heard+=1
        return response

    def arm(self,scope,cut,action,key):
        with sqlite3.connect(self.file) as c:
            ask,response=c.execute("select ask,response from accepted order by n desc limit 1").fetchone()
            assert json.loads(ask)==["select",cut] and json.loads(response)==["accepted",action]
            c.execute("insert into pending values(?,?,?,?)",(scope,cut,json.dumps(action),key))

    def restart(self,scope,cut,key,action):
        with sqlite3.connect(self.file) as c:
            past=[(json.loads(a),json.loads(b)) for a,b in c.execute(
                  "select ask,response from accepted order by n")]
            row=c.execute("select digest,cut,action,key from pending").fetchone()
        assert row==(scope,cut,json.dumps(action),key)
        assert past[0][0][1]==scope and past[-1]==(["select",cut],["accepted",action])
        prior=self.child
        prior.kill(); assert prior.wait(timeout=4)!=0
        prior.stdin.close();prior.stdout.close()
        self.child=self.spawn()
        for command,response in past:
            assert self.exchange(command)==response
        self.restarts+=1

    def resolution(self,key,receipt):
        with sqlite3.connect(self.file) as c:
            assert c.execute("select key from pending").fetchall()==[(key,)]
            c.execute("insert into resolved values(?,?)",(key,json.dumps(receipt)))
            c.execute("delete from pending where key=?",(key,))

    def close(self):
        self.child.stdin.close();assert self.child.wait(timeout=4)==0;self.child.stdout.close()

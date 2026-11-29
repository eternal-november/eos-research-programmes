"""Trusted synchronous observer of the actual common writer, not controller input."""
from pathlib import Path
import json,os
import reporting
_native_confirm=reporting.confirm
root=Path(os.environ['I1_WRITER_EVENTS'])

def monitor(db,peer,q,reply,decoder):
    filename=db.execute('PRAGMA database_list').fetchone()[2]
    path=Path(filename)
    # Original runtime is a serialized fixture. These snapshots do not
    # claim to be a concurrent atomic read around an arbitrary writer.
    # The effect's own BEGIN IMMEDIATE and authorization query are unmodified.
    def dump():
        raw=db.execute('select evidence,confirmed from report where key=?',(q.key,)).fetchone()
        scope=tuple(x for x, in db.execute('select peer from confirm_scope where key=? order by peer',(q.key,)))
        exact=None if raw is None else tuple(decoder(raw[0]))
        return raw,scope,exact
    pre,scope,value=dump()
    outcome=_native_confirm(db,peer,q,reply,decoder)
    post,scope_after,body=dump()
    rec={'mission':path.name,'case':path.parent.name,'key':q.key,'kind':q.kind,
         'before':pre,'after':post,'before_scope':scope,'after_scope':scope_after,
         'body':value,'after_body':body,'sent_peer':peer,
         'reply_key':reply.query.key,'reply_body':reply.value,'accepted':outcome}
    with (root/'entry.jsonl').open('a') as out:out.write(json.dumps(rec)+'\n')
    return outcome

def install():
    assert reporting.confirm is _native_confirm
    reporting.confirm=monitor

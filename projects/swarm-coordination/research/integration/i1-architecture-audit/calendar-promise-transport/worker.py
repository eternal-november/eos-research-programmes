import json,os,sys
from writers import commit_entry,db
if __name__=='__main__':
    result=commit_entry(db(sys.argv[1]),int(sys.argv[2]))
    if result[0]=='committed' and sys.argv[3]=='crash':
        os._exit(73)
    print(json.dumps(result))

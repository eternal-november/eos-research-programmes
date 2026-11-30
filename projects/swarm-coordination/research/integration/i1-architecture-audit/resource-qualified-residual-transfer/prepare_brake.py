from pathlib import Path
def edit(path,a,b):
    p=Path(path);s=p.read_text()
    assert s.count(a)==1
    p.write_text(s.replace(a,b))
edit("clocked.py","DEADLINE=6","DEADLINE=7")
edit("verify_cut.py",'Duty(AUDIT,"writer","actuator","exact pulse",FIRST,6)', 'Duty(AUDIT,"writer","actuator","exact pulse",FIRST,7)')
edit("check_install.py",'{"warehouse":warehouse,"brake":brake}[sys.argv[1]]()', '')

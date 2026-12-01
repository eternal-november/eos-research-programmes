"""Native qualifier controls for the shared port, not a comparative baseline."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
import json,sys,subprocess
from installation import installed,hashes
ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT/'held/input'))
from radio_io import Radio
with TemporaryDirectory() as tmp, closing(Radio(6)) as r:
    root=Path(tmp); t=root/'relay'
    frame=b'\x53\x07\x0c\x01\x02\x01'
    assert r.send('19.875','Side','Far',b'Q')[2]==b'Q'
    first=r.send('22','J','A',frame)[2]
    assert first==frame
    with installed(t,'cave','A') as q:
        assert q('custody','J','A',first.hex(),'22') is None
        assert q('audit')==[]
        # The actual booked receiver grants authority later.
        notice=r.send('23.125','P','A',b'b')[2]
        assert notice==b'b' and q('permit','P','A',notice.hex(),'185/8')=='permit'
    second=r.send('24.25','J','A',frame)[2]
    assert second==frame
    with installed(t,'cave','A') as q:
        assert q('custody','J','A',second.hex(),'97/4')==frame.hex()
        assert q('custody','J','A',second.hex(),'32') is None
        assert q('audit')==[['custody',frame.hex(),'97/4'],['permit','62','185/8']]
    # A different role may run exactly the same image, but cannot inherit
    # another endpoint's stored receipt automatically.
    p=subprocess.run([sys.executable,'-I',str(Path(__file__).resolve().parent/'transition_port.py'),
        str(Path(__file__).resolve().parent/'installed.json'),'cave','Surface2'],cwd=t,
        input='["audit"]\n',capture_output=True,text=True,check=False)
    assert p.returncode!=0 and not p.stdout
    with installed(t,'cave','A') as q:
        assert len(q('audit'))==2
print(json.dumps(dict(installation=hashes(),foreign_role_refused=True,no_permission_rejected=True,
    same_image_recovered_receipt=True,expired_refused=True,independent=True),sort_keys=True))

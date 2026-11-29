from pathlib import Path
from hashlib import sha256
text=Path('shim.cpp').read_text()
for path,i,j in [
    ('PerformAction.cpp','void PerformAction::Active::cancel()','void PerformAction::Active::kill()'),
    ('PerformAction.cpp','void PerformAction::Active::kill()','void PerformAction::Active::_execute_action()'),
    ('RobotUpdateHandle.cpp','void RobotUpdateHandle::ActionExecution::finished()','bool RobotUpdateHandle::ActionExecution::okay'),
    ('RobotUpdateHandle.cpp','void RobotUpdateHandle::ActionExecution::set_automatic_cancel','auto RobotUpdateHandle::ActionExecution::identifier'),
    ('internal_RobotUpdateHandle.hpp','    ~Data()','  static ActionExecution make'),
]:
    source=Path(path).read_text()
    start=source.index(i)
    end=source.index(j,start+1)
    snippet=source[start:end].split('//==============================================================================')[0].strip()
    if i=='    ~Data()':
        assert snippet.endswith('};')
        snippet=snippet[:-2].rstrip()
    assert snippet in text, path
for row in Path('INPUT_HASHES.txt').read_text().splitlines():
    h,name=row.split()
    assert h==sha256(Path(name).read_bytes()).hexdigest(),name

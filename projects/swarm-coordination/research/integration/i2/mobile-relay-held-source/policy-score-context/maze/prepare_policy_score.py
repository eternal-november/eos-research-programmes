"""Mechanical, deliberately small harness extension of the pinned gate replay."""
from pathlib import Path

def replace_once(text, before, after):
    assert text.count(before) == 1, before
    return text.replace(before, after)

def main():
    here=Path(__file__).resolve().parent
    p=here.joinpath('paired_gate_response.py').read_text()
    for before,after in (
        ('charged_earlier=None):', 'charged_earlier=None,score_scope=None):'),
        ('            local_epoch=2',
         '''            if score_scope is not None:
                score_scope.cue(radio)
            local_epoch=2'''),
        ('                got=radio.send',
         '''                if score_scope is not None:
                    score_scope.serve_older(radio,c)
                got=radio.send'''),
        ('                assert older==second_report',
         '''                if score_scope is None:
                    assert older==second_report
                else:
                    score_scope.observe_old(radio,older)'''),
    ):
        p=replace_once(p,before,after)
    here.joinpath('_policy_score_source.py').write_text(p)

if __name__=='__main__':main()

"""Separable terminal-qualification and current operating-permit queries."""
def terminal(report, request, retired_generation):
    # The record belongs to the named old effect source. Replacement of
    # the destination's active clock does not rewrite this historical fact.
    if not report:return None
    key,generation,status=report
    if (key,generation)!=(request,retired_generation):return None
    if status not in ("settled","fenced_empty"):return None
    return status

def candidates(stamp, bridge, expected_era):
    epoch,value=stamp
    if epoch!=expected_era:return None
    if epoch=="A":
        return (value,)
    possible=(value,value+1)
    if bridge is None:return possible
    source,target,drift=bridge
    if (source,target)!=("A",expected_era) or drift not in (0,1):return possible
    return (value+drift,)

def act(report,expected_job,retired,stamp,bridge,active,operating_grant,prior):
    old=terminal(report,expected_job,retired)
    if old=="settled":return (old,"already_complete")
    if old!="fenced_empty":return (old,"withhold")
    if prior=="settled":return (old,"already_complete")
    if prior!="fenced_empty":return (old,"withhold")
    holder,era,start,stop=operating_grant
    if active!=holder:return (old,"withhold")
    cuts=candidates(stamp,bridge,era)
    if cuts is not None and all(start<=t<stop for t in cuts):
        return (old,"apply")
    return (old,"withhold")

def tests():
    report=("inspection",2,"fenced_empty")
    second=("C","B",0,3)
    assert act(report,"inspection",2,("B",2),None,"C",second,"fenced_empty")==("fenced_empty","withhold")
    assert act(report,"inspection",2,("A",2),None,"C",second,"fenced_empty")==("fenced_empty","withhold")
    assert act(report,"inspection",2,("B",2),("A","B",0),"C",second,"fenced_empty")==("fenced_empty","apply")
    assert act(report,"inspection",2,("B",2),("A","B",1),"C",second,"fenced_empty")==("fenced_empty","withhold")
    assert act(report,"inspection",2,("B",2),("A","B",0),"R",second,"fenced_empty")==("fenced_empty","withhold")
    assert act(("inspection",2,"settled"),"inspection",2,("B",2),None,"C",second,"fenced_empty")==("settled","already_complete")

    assert act(report,"inspection",2,("B",2),("A","B",0),"C",second,"still_open")==("fenced_empty","withhold")
    assert act(report,"inspection",2,("B",2),None,"C",second,"settled")==("fenced_empty","already_complete")

if __name__=="__main__":tests()

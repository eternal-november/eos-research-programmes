"""No scenario names in the generic admission law."""
from future_cover import JointCover

class Cover:
    def __init__(self,*maps):self.maps=frozenset(frozenset(m.items()) for m in maps)
    def joined(self,support):return self.maps

first=Cover({():'enter',(('enter','observed'),):'left'})
second=Cover({():'enter',(('enter','observed'),):'right'})
separated=Cover({():'enter',(('enter','other-observed'),):'right'})
assert not JointCover(('u','v'),{'u':first}).joined({1})
assert not JointCover(('u','v'),{'u':first,'v':second}).joined({1})
thru=JointCover(('u','v'),{'u':first,'v':separated}).joined({1})
assert len(thru)==1 and len(next(iter(thru)))==3
print('missing future cover and indistinguishable incompatible continuations rejected')

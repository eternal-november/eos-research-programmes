"""Abstract exact calculation and empirical expected state projection."""
from itertools import product
import json
def main():
    for z in product((False,True),('seal','live'),(4,8),(False,True),
                     ('normal','lost','retimed'),('ok','grant-lost','receipt-lost')):
        prior,when,cap,held,fault,witness=z
        found=fault=='retimed' or (fault=='normal' and not held)
        state=('liability' if prior else 'retired' if when=='seal' else None) if found else None
        booked=cap==8 or state=='retired'
        result=booked and witness!='grant-lost'
        settled=result and witness!='receipt-lost'
        ledger=[['old',4,state or 'held']]
        if booked:ledger.insert(0,['entrant',4,'spent' if settled else 'held'])
        print(json.dumps(dict(case=z,state=[state,booked,result,settled,ledger])))
if __name__=='__main__':main()

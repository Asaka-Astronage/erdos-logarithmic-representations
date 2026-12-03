"""Search exact separators for consecutive target groups via the earlier phase-I routine."""
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "02"))
import pricing
from cores import allowed
def run(k,m,n,width):
    def columns(k,m,t):
        masks=allowed(k,m,t)
        for s in range(max(1,t-width+1),t):
            ok=allowed(k,m,s)
            masks=masks[np.isin(masks% (1<<s),ok)]
        return masks
    pricing.allowed=columns
    report=pricing.write
    def save(name,data):
        data['width']=width
        report('window_'+str(width)+'_'+name,data)
    pricing.write=save
    pricing.run(k,m,n)
if __name__=='__main__':run(*map(int,sys.argv[1:]))

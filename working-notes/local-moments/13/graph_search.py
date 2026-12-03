"""Choose mirror pairs for signed-cycle examples. The verification uses actual sets."""
from pathlib import Path
import json


def build(k, start):
    targets = list(range(start,start+2*k,2))
    old = set()
    occupied = set(targets)
    rows = []
    for edge, n in enumerate(targets):
        # Require equal labels on successive edges of the path and opposite
        # labels on its closing edge. Four mirror pairs encode each constraint.
        row = []
        for vertex, complement in [(edge, False), ((edge+1)%k, edge!=k-1)]:
            for value in range(2):
                for a in range(start//4, start//3+1):
                    b=n-a
                    if a%2!=1 or a in old or b in old or a==b:
                        continue
                    new=[2*a,2*b]+[x+d for x in old for d in (a,b)]
                    if len(new)==len(set(new)) and occupied.isdisjoint(new):
                        break
                else:
                    return None
                old.update([a,b])
                occupied.update(new)
                row.append([vertex,value,value^complement,a,b])
        rows.append(row)
    return dict(start=start,k=k,rows=rows)


if __name__=='__main__':
    examples=[]
    for k in [3,4,5]:
        for start in [256,512,1024,2048,4096,8192,16384,32768,65536]:
            data=build(k,start)
            if data:
                examples.append(data)
                print(k,start)
                break
        else:
            raise RuntimeError(k)
    Path('signed_cycles.json').write_text(json.dumps(examples,separators=(',',':'))+'\n')

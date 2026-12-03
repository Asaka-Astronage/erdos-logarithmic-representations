"""Compare integer-ordered and occupied-coordinate suffix enumeration."""
import argparse
import json
import subprocess
from extend import child
from isolated_search import isolated
from suffix_audit import E
from sat import validate


def event_profile(base, prefix, horizon, extra=False):
    a0,b0 = (set(base[c]) for c in 'AB')
    initial = (0, 0, (0, 0), (0,)*3, (0,)*3)
    for z in range(prefix+1):
        initial = child(initial, z, (z in a0)+2*(z in b0))
        assert initial is not None
    best = free = -1
    nodes = 0
    wider = {4:-1,8:-1}
    stages = -1

    def visible(mask, x):
        low=max(1,x//8)
        return (mask & ((1 << (x+1))-1) & ~((1 << low)-1)).bit_count() >= 2

    def visit(state, previous):
        nonlocal best, free, nodes, stages
        nodes += 1
        covered = state[2][0]
        gap = (covered ^ (covered+1)).bit_length()-1
        assert previous < gap <= horizon
        free = max(free, gap-1)
        if gap-1 > best:
            # For a fixed set, T < 8*(s+1) iff floor(T/8) <= s, with s
            # the second-largest isolated point. All admitted points are <= T.
            bound = gap-1
            for side in state[:2]:
                mask = isolated(side,2) & ~1
                second = (mask ^ (1 << (mask.bit_length()-1))).bit_length()-1 if mask else -1
                bound = min(bound, 8*(second+1)-1)
            if bound >= previous:
                best = max(best, bound)
        if extra:
            for radius in (4,8):
                if radius==8 and gap-1<=wider[8]:
                    continue
                bound = gap-1
                for side in state[:2]:
                    mask=isolated(side,radius) & ~1
                    if mask.bit_count()<2:
                        bound=-1
                        break
                    mask ^= 1 << (mask.bit_length()-1)
                    bound=min(bound,8*mask.bit_length()-1)
                if bound < previous:
                    continue
                wider[radius]=max(wider[radius],bound)
                if radius==4 and bound>stages:
                    masks=[(isolated(state[0],h),isolated(state[1],h)) for h in (1,2)]
                    for T in range(bound,max(previous-1,stages),-1):
                        if all(visible(m,T//divisor) for ms,divisor in zip(masks,(4,2)) for m in ms):
                            stages=T
                            break
        for z in range(previous+1, gap+1):
            for membership in (1, 2, 3):
                after = child(state,z,membership)
                if after is not None:
                    visit(after,z)
    visit(initial,prefix)
    summary = dict(greatest_T=free, isolated_T=best, events=nodes)
    if extra:
        summary.update(wider=wider,stage4_T=stages)
    return summary


def main(prefix, extra=False):
    base = json.loads((E/'isolated_2_3_2.json').read_text())
    raw = '\n'.join(' '.join(map(str, [len(base[c]), *base[c]])) for c in 'AB')
    horizon = 450
    cmd = ['./suffix_check',str(horizon),str(prefix),'2','0','profile']
    dense = json.loads(subprocess.check_output(cmd,input=raw,text=True))
    assert not dense['clipped']
    for label, cols in (('greatest_T',('free_A','free_B')),('isolated_T',('A','B'))):
        a,b = (dense[c] for c in cols)
        validate(a,b,2,3,-1,dense[label],0,'global',True)
        assert all({x for x in v if x<=prefix}=={x for x in base[c] if x<=prefix}
                   for v,c in zip((a,b),'AB',strict=True))
    path = E/f'suffix_profile_{prefix}.json'
    path.write_text(json.dumps(dict(prefix=prefix,**dense))+'\n')
    result = event_profile(base,prefix,horizon,extra)
    assert all(dense[label]==result[label] for label in ('greatest_T','isolated_T'))
    path.write_text(json.dumps(({'prefix':prefix,**dense}|result))+'\n')
    print(prefix,dense['greatest_T']+2,dense['isolated_T']+2,dense['nodes'],result['events'],flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('prefix',nargs='*',type=int,default=[41,40])
    cli.add_argument('--extra',action='store_true',help='test radii 4 and 8 and the three intermediate scales')
    options=cli.parse_args()
    for p in options.prefix:
        main(p,options.extra and p==40)

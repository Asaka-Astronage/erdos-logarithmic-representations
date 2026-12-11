exec(open('check_A.py').read().split('# 較正')[0])
for p in [151,211]:
    W=[[(w*t%p,w*t*t%p,w*t**3%p) for t in range(p)] for w in (1,2,3)]
    m,pr,mx,_=run(W,p,3); print(f"calib weights123 p={p} miss={m:.5f} pred={pr:.5f} ratio={m/pr:.3f} maxR3={mx}",flush=True)

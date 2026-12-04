import itertools, random
random.seed(1)
for b in (2,3):
    for T in (4,5,6):
        worst=9
        for t in range(40):
            dens=random.random()
            E=set(pt for pt in itertools.product(range(T),repeat=b) if random.random()<dens)
            if not E: continue
            p=len(E)/T**b; tot=0
            for pairs in itertools.product(itertools.product(range(T),repeat=2),repeat=b-1):
                for y in range(T):
                    if all(tuple(pairs[i][e[i]] for i in range(b-1))+(y,) in E for e in itertools.product((0,1),repeat=b-1)): tot+=1
            EV=tot/T**(2*(b-1)); worst=min(worst,EV/(T*p**(2**(b-1))))
        print('E1 b',b,'T',T,'min EV/(T p^{2^{b-1}})',round(worst,4))

"""Additional inert primes for the fixed coordinate swap."""
from bench import curve_k, metrics, write_csv

def main():
    rows=[]
    for p in (101,127):
        assert pow(170,(p-1)//2,p)==p-1
        k=curve_k(p)
        _,base=metrics('K',p,k)
        holes=(base==0).reshape((p,)*3)
        row,_=metrics('swap_yz',p,k+[c[:,[0,2,1]] for c in k])
        row.update(old_holes=int(holes.sum()),paired_old=int((holes&holes.swapaxes(1,2)).sum()),
                   independent=f'{int(holes.sum())**2/p**3:.8f}')
        rows.append(row)
        print(row,flush=True)
    write_csv('flag_stress.csv',rows)

if __name__=='__main__':
    main()

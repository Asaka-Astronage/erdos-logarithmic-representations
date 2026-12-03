"""Weighted full seventh and eighth shells under the hereditary cap and a local mesh window."""
from math import ceil,exp,log,pi,sqrt
def rate(k,mu):return k*log(k/mu)-k+mu
# The coefficient stays at 60 through 2^64, then rises to 65.
shells=[(8,105,60),(16,121,60),(32,141,60),(64,166,60),(128,197,65),(256,233,65),(512,277,65)]
rep=sum((1+4*sqrt(2*mu/pi)*2**(b/2))*exp(-rate(k-1,mu)) for b,k,mu in shells)
# Two endpoints see no more than 2*(2^16+100) small or large mesh windows.
win=2*(2**16+100)*exp(-rate(74,8.3))
xi=.0015
assert rep+win<xi
print('sum forcing risks for all ordinary caps',rep,'all windows',win)
low=sum(end*exp(-(1-xi)*b) for end,b in ((1523,12),(2**16,47.64),(2**32,55.21),(2**66,59.7)))
print('Probability of any hole below 2^66, excluding 4,5',low)
# Weighted contribution at and after H0, with endpoints split to remove coefficient change.
for bit in (256,512):
    mean=8*(1+2**(88/8))*exp(-(1-xi)*59.99)+8*(1+2**(bit/8))*exp(-(1-xi)*64.97)
    print('J',7 if bit==256 else 8,'expected excess weight',mean,'conditional on early coverage',mean/(1-low))

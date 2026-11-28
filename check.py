"""Exact rational checks of n times the geometric-polynomial derivative residual."""
from fractions import Fraction as Q
from math import factorial

def atan_bounds(q, terms):
    x=Q(1,q)
    lo=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms))
    other=lo+(-1)**terms*x**(2*terms+1)/(2*terms+1)
    return min(lo,other),max(lo,other)

a,b=atan_bounds(5,90)
c,d=atan_bounds(239,90)
pi_lo,pi_hi=16*a-4*d,16*b-4*c
assert 3 < pi_lo < pi_hi < 4
t=Q(-1,2)
row=[1]
for n in range(1,129):
    row=[0]+[(row[j-1]+(j*row[j] if j<len(row) else 0)) for j in range(1,n+1)]
    if n%4:
        continue
    slope=sum(j*factorial(j)*v*t**(j-1) for j,v in enumerate(row) if j)
    assert sum(factorial(j)*v*t**j for j,v in enumerate(row))==0
    # n * (D_n - J_{n+1}) at the midpoint; use outward endpoints for the negative coefficient.
    factor=t*(1+t)**2*slope/factorial(n)
    assert factor<0
    lower,upper=[factor*p**(n+2)+2*n for p in (pi_hi,pi_lo)]
    assert lower<upper<-2, n
print('All 32 exact derivative comparisons at n=4,8,...,128 give n*(D_n-J_(n+1)) < -2.')

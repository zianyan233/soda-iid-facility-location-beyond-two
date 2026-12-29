"""Independent finite checks of the metric/credit table and limit arithmetic."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial

def check(n):
    leaves = list(product(range(n),repeat=2))
    subsets = [frozenset(s) for j in range(n+1) for s in combinations(leaves,j)]
    sites = ([(0,x) for x in leaves] + [(1,g) for g in range(n)]
             + [(2,S) for S in subsets])
    def d(a,b):
        if a == b: return 0
        if a[0] > b[0]: return d(b,a)
        if a[0] != 0: return 3 if a[0] != b[0] else 4
        x,y = a[1],b[1]
        if b[0] == 0: return 2 if x[0] == y[0] else 4
        if b[0] == 1: return 1 if x[0] == y else 4
        return 2 if x in y else 4
    D = [[d(a,b) for b in sites] for a in sites]
    I = range(len(sites))
    for i in I:
        credit = [4-D[i][j] for j in range(n*n)]
        assert max(credit)+Q((n-1)*sum(credit),n*n) <= 6
        for j in I:
            assert (D[i][j]==0)==(i==j) and D[i][j]==D[j][i]
            assert all(D[i][j] <= D[i][k]+D[k][j] for k in I)
    print('n',n,'sites',len(I),'ordered triples',len(I)**3,'passed')

for n in range(1,4): check(n)
s = sum(Q(6-i,factorial(i)) for i in range(6))
assert s==Q(1631,120)
upper = sum(Q(1,factorial(i)) for i in range(13))+Q(2,factorial(13))
L=4/(7-s/upper)
assert L==Q(22569063316,11283997123) and L>Q(200009,100000)
print('Strict rational lower estimate for the limiting ratio:',L)

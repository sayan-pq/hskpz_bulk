"""Exact rational checks of the deletion identity, original TeX lines 777–815.

Run with Python 3.10+ and no third-party packages. Vertex states are four-tuples
in the paper's (west, south, east, north) order.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

EMPTY, FULL = (0,0,0,0), (1,1,1,1)
NORTH, EAST = (0,1,0,1), (1,0,1,0)
WN, SE = (1,0,0,1), (0,1,1,0)


@cache
def rows(n, south):
    choices = []
    for north in product(range(2), repeat=n):
        west = 1
        row = []
        for s, t in zip(south, north):
            east = west + s - t
            if east not in (0, 1):
                break
            row.append((west, s, east, t))
            west = east
        else:
            if west == 0:
                choices.append((tuple(row), north))
    return choices


@cache
def configs(n):
    def grow(south, partial):
        if len(partial) == n:
            assert all(south)
            yield partial
        else:
            for row, north in rows(n, south):
                yield from grow(north, partial+(row,))
    return tuple(grow((0,)*n, ()))


def spectral(regime):
    # Group elements encode (cos(x),sin(x)), (1,x), or (cosh(x),sinh(x)).
    if regime == "D":
        sign = -1
        def shift(t): return (1-t*t)/(1+t*t), 2*t/(1+t*t)
        gamma = F(3,5), F(4,5)
        shifts = list(map(shift, [F(1,16),F(1,10),F(1,6)]))
    elif regime == "C":
        sign = 0
        gamma = F(1), F(1)
        shifts = [(F(1),t) for t in (F(1,10),F(1,4),F(1,2))]
    else:
        sign = 1
        def shift(t): return (t+1/t)/2, (t-1/t)/2
        gamma = shift(F(2))
        shifts = list(map(shift, [F(11,10),F(6,5),F(7,5)]))
    def add(u,v):
        return u[0]*v[0]+sign*u[1]*v[1], u[1]*v[0]+u[0]*v[1]
    def sub(u,v): return add(u,(v[0],-v[1]))
    def weights(z): return sub(gamma,z)[1], add(gamma,z)[1], add(gamma,gamma)[1]
    return shifts, sub(gamma,shifts[1]), add, weights


def state_weight(vertex, abc):
    return abc[0] if vertex in (EMPTY,FULL) else abc[1] if vertex in (NORTH,EAST) else abc[2]


def acceptance(grid, start, q, a, b, c):
    n = len(grid)
    theta, turn = 1/q, (c/b)**2
    pzero, eta = 1/(1+turn/(q-1)), (a/c)**2

    def visit(vertex, probe):
        if vertex == EMPTY: return F(1)
        if vertex == WN and probe == SE: return eta
        return F(0)

    @cache
    def follow(s, x):
        if s == n: return F(0)
        row = grid[s]
        total = pzero * visit(row[x], NORTH) * follow(s+1,x)
        partial = visit(row[x], SE)
        for y in range(x+1,n):
            d = y-x
            total += turn*pzero*theta**d*partial*visit(row[y],WN)*follow(s+1,y)
            partial *= visit(row[y], EAST)
        # All increments of size at least n-x give the same truncated east exit.
        return total + partial*turn*pzero*theta**(n-x)/(1-theta)
    return follow(0,start)


def run():
    one = (F(1),F(0))
    checks = 0
    assert [len(configs(n)) for n in range(1,6)] == [1,2,7,42,429]
    for regime in ("D","C","AF"):
        shifts, zeta, add, weight = spectral(regime)
        a,b,c = weight(one)
        a0,b0,_ = weight(shifts[1])
        q = a*b0/(b*a0)
        for n in range(1,5):
            base = [(g,prod(state_weight(v,(a,b,c)) for row in g for v in row)) for g in configs(n)]
            den = sum(w for g,w in base)
            pm = [sum(w*acceptance(g,n-1-m,q,a,b,c) for g,w in base)/den for m in range(n)]
            for xi in shifts:
                ax,bx,_ = weight(xi)
                decay = q/(a*bx/(b*ax))  # exp(-k)
                lhs = 1-(1-decay)*sum(decay**m*p for m,p in enumerate(pm))
                sites = [[weight(add(xi if s==0 else one, zeta if j==n else one))
                          for j in range(n+1)] for s in range(n+1)]
                Z = sum(prod(state_weight(v,sites[s][j]) for s,row in enumerate(g)
                             for j,v in enumerate(row)) for g in configs(n+1))
                rhs = Z/(c*(bx*weight(zeta)[1])**n*den)
                assert lhs == rhs, (regime,n,xi,lhs,rhs)
                checks += 1
        print(f"{regime}: 12 rational equalities, including negative, zero, and positive k.")
    print(f"PASS: {checks} exact finite-volume deletion identities.")


if __name__ == "__main__":
    run()

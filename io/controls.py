"""Small, exact, single-threaded checks for the Ramsey argument, not a proof by enumeration."""
from functools import lru_cache
from itertools import combinations, permutations

def count(G, u=frozenset()):
    V = set(range(len(G))) - set(u)
    comps = []
    while V:
        root = V.pop()
        c = {root}
        queue = [root]
        while queue:
            v = queue.pop()
            fresh = {w for w in V if G[v][w] == 'G'}
            c.update(fresh)
            queue.extend(fresh)
            V -= fresh
        comps.append(c)
    return sorted(map(len,comps)), sum(len(c)%2 for c in comps)

def match(G):
    @lru_cache(None)
    def best(vertices):
        if not vertices:
            return ()
        x,*rest = vertices
        options = [best(tuple(rest))]
        for y in rest:
            if G[x][y] == 'G':
                options.append(((x,y),)+best(tuple(z for z in rest if z != y)))
        return max(options,key=len)
    M = best(tuple(range(len(G))))
    assert len(set(w for e in M for w in e)) == 2*len(M)
    assert all(G[x][y]=='G' for x,y in M)
    return M

def graph(n,col):
    M = [['.' if i==j else col(i,j) for j in range(n)] for i in range(n)]
    assert all(M[i][j]==M[j][i] and M[i][j] in 'RGB' for i,j in combinations(range(n),2))
    return M

def paw(M,induced=False):
    # Check the four required edges on an injection. The deliberate mutant forbids two more.
    return any(M[x][y]==M[x][z]==M[y][z]==M[x][w]=='B'
               and (not induced or (M[y][w]!='B' and M[z][w]!='B'))
               for x,y,z,w in permutations(range(len(M)),4))

def triangle_extension(M):
    # Independent predicate: one vertex has a pair of adjacent blue neighbours and a third one.
    for row in M:
        B = [y for y,col in enumerate(row) if col=='B']
        if len(B)>=3 and any(M[y][z]=='B' for y,z in combinations(B,2)):
            return True
    return False

def check(G,t,m,U,components,nu):
    sizes,q = count(G,U)
    M = match(G)
    assert sizes==components and len(M)==nu and 2*nu==len(G)+len(U)-q
    assert max(row.count('R') for row in G)==t-1 and nu<m
    assert not paw(G) and not triangle_extension(G)
    print(f" N={len(G)} ν={nu} U={sorted(U)} sizes={sizes} q={q} M={M}")

def calibrate(t,m):
    L = max(2*m+t,2*t+m)
    A = graph(t+2*m-1,lambda i,j:'R' if max(i,j)<t else 'G' if min(i,j)>=t else 'B')
    B = graph(2*t+m-1,lambda i,j:'G' if max(i,j)>=2*t else 'R' if i//t==j//t else 'B')
    print(f"t={t} m={m} L={L} A then B")
    check(A,t,m,set(),[1]*t+[2*m-1],m-1)
    W = set(range(2*t,len(B)))
    if m-1<=2*t:
        check(B,t,m,W,[1]*(2*t),m-1)
    else:
        check(B,t,m,set(),[len(B)],len(B)//2)
    assert (len(A)==L-1)==(m>=t) and (len(B)==L-1)==(t>=m)
    if t<=m:
        # Smallest singleton x and largest clique C leave only t-1 red neighbours.
        assert len(A)-1-(2*m-1)==t-1 and all(A[0][i]=='R' for i in range(1,t))
    if t>=m:
        # Across the two red cliques the restricted red sets are disjoint and cover T.
        T = set(range(2*t))-{0,t}
        R = [{i for i in T if B[x][i]=='R'} for x in (0,t)]
        assert B[0][t]=='B' and len(T)==2*t-2 and not R[0]&R[1] and R[0]|R[1]==T

def main():
    assert __debug__
    for t,m in ((4,5),(4,4),(4,3),(5,3),(4,9),(4,10),(4,11)):
        calibrate(t,m)
    blue = graph(4,lambda i,j:'B')
    isolated = graph(4,lambda i,j:'B' if max(i,j)<3 else 'R')
    green = graph(2,lambda i,j:'G')
    assert paw(blue) and triangle_extension(blue) and not paw(blue,True)
    assert not paw(isolated) and not triangle_extension(isolated)
    assert count(green)==([2],0) and len(match(green))==1 and 2*len(match(green))>2-1
    print("K4 ordinary=True induced=False; isolated blue K3 paw=False; green K2 q=0 k=1")
    # Same U: on a green P3 with red closing edge, minimum s and maximum q conflict.
    path = graph(3,lambda i,j:'G' if abs(i-j)==1 else 'R')
    rows = [(len(U),count(path,U)[1]) for i in range(4) for U in combinations(range(3),i)]
    assert (0,1) in rows and (1,2) in rows and (0,2) not in rows
    assert min(3+s-q for s,q in rows)==2*len(match(path))==2
    assert 3+min(s for s,q in rows)-max(q for s,q in rows)==1
    print("P3 same U true 2ν=2; mixing min s and max q gives 1")
    # N=L, t=4, m=5. A,C removal sharp. Taking C as second endpoint breaks the size bound.
    t,m = 4,5
    G = graph(14,lambda i,j:'G' if min(i,j)>=5 else 'R' if max(i,j)<4 else 'B')
    assert count(G)==([1]*5+[9],6) and len(match(G))==4
    assert G[0][4]==G[0][5]=='B' and 14-1-9==4<2*t-1<=14-1-1
    assert paw(G) and triangle_extension(G)
    print("L=14: largest endpoint leaves 4<7; allowed endpoint leaves 12; paw=True")
    # An even component, tied extrema and no singleton need no case assumption.
    for sizes in ((1,1,1,1,1,1,2,6),(3,3,3,3,3,3),(1,1,1,1,1,1,3,3)):
        a,*rest,c = sizes
        for b in rest:
            assert sum(sizes)>=2*(a+b)+len(sizes)-4
    print("PASS lower graphs=14; red-star, matching and paw checked; deliberate semantic errors detected")
if __name__=='__main__':
    main()

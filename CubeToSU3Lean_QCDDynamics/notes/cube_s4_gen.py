import itertools
def bit(v,k): return (v>>k)&1
def mk(x,y,z): return (x<<2)|(y<<1)|z
def coords(v): return (bit(v,2),bit(v,1),bit(v,0))
P=tuple(mk(*(lambda x,y,z:(y,z,x))(*coords(v))) for v in range(8))
X=tuple(v^3 for v in range(8))
T=tuple(mk(*(lambda x,y,z:(x,z,y))(*coords(v))) for v in range(8))
I=tuple(range(8))
def comp(g,h): return tuple(g[h[v]] for v in range(8))
def bfs(gens):
    names={I:[]}; order=[I]; q=[I]
    while q:
        g=q.pop(0)
        for n,s in gens:
            h=comp(g,s)
            if h not in names: names[h]=names[g]+[n]; order.append(h); q.append(h)
    return order,names
GA,wa=bfs([('P',P),('X',X)])
G,w=bfs([('P',P),('X',X),('T',T)])
print(len(GA),len(G))
def d(v): return min(v,7-v)
def act(g): return tuple(d(g[v]) for v in range(4))
def parity(p): return sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])%2
print(sorted(set(act(g) for g in G))==sorted(itertools.permutations(range(4))))
print(all(parity(act(g))==0 for g in GA), len(set(act(g) for g in GA)))
# order distribution
def order(g):
    k=1;h=g
    while h!=I: h=comp(h,g);k+=1
    return k
from collections import Counter
print(Counter(order(g) for g in GA), Counter(order(g) for g in G))
print('-I in G', tuple(v^7 for v in range(8)) in G)
L=lambda gs: "[" + ",\n   ".join("["+", ".join(map(str,g))+"]" for g in gs) + "]"
W=lambda gs,ws: "[" + ", ".join('"'+''.join(ws[g])+'"' for g in gs) + "]"
perms=list(itertools.permutations(range(4)))
even=[p for p in perms if parity(p)==0]
open('data.lean','w').write(f"""def GA : List (List (Fin 8)) :=
  {L(GA)}

def wordsA : List String := {W(GA,wa)}

def G24 : List (List (Fin 8)) :=
  {L(G)}

def words24 : List String := {W(G,w)}

def allPerm4 : List (List (Fin 4)) :=
  [{', '.join('['+', '.join(map(str,p))+']' for p in perms)}]

def evenPerm4 : List (List (Fin 4)) :=
  [{', '.join('['+', '.join(map(str,p))+']' for p in even)}]
""")
print(P,X,T)

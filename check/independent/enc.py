"""Independent encoder for the rows of ledger.tsv.  Written from proof.md; shares no code with generate.cpp.
Literals: 1 = true, -1 = false (clause 1 is the unit '1').
Names are abstract points under an unknown strict weak order (ties = same point).
P(i,j,k) means 'i<j<k and cup', N(i,j,k) means 'i<j<k and cap'."""
import itertools, sys

class Enc:
    def __init__(s, n, lts, les, distinct):
        s.n = n; s.nv = 1; s.c = ["1 0"]
        LT = [[False]*n for _ in range(n)]; LE = [[i == j for j in range(n)] for i in range(n)]
        for i, j in lts: LT[i][j] = LE[i][j] = True
        for i, j in les: LE[i][j] = True
        ch = True
        while ch:
            ch = False
            for k in range(n):
                for i in range(n):
                    if not LE[i][k]: continue
                    for j in range(n):
                        if LE[k][j]:
                            if not LE[i][j]: LE[i][j] = ch = True
                            if (LT[i][k] or LT[k][j]) and not LT[i][j]: LT[i][j] = ch = True
        assert not any(LT[i][i] for i in range(n)), "contradictory order facts"
        s.lt = [[-1]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j: s.lt[i][j] = 1 if LT[i][j] else -1 if LE[j][i] else s.new()
        s.distinct = distinct
        s.succ = [[j for j in range(n) if s.lt[i][j] != -1] for i in range(n)]
        s.succs = [set(x) for x in s.succ]
        s.eqp = [(i, j) for i in range(n) for j in range(i+1, n) if s.lt[i][j] != 1 and s.lt[j][i] != 1]
        s.order(); s.signs(); s.ranks(); s.pins(); s.chains()
    def new(s): s.nv += 1; return s.nv
    def add(s, *l):
        if 1 in l: return
        s.c.append(" ".join([str(x) for x in l if x != -1]) + " 0")
    def order(s):
        n, lt = s.n, s.lt
        for i in range(n):
            for j in range(i+1, n): s.add(-lt[i][j], -lt[j][i])
        for i, j, k in itertools.permutations(range(n), 3): s.add(-lt[i][k], lt[i][j], lt[j][k])
        for i, j in s.distinct: s.add(lt[i][j], lt[j][i])
    def signs(s):
        n, lt, add = s.n, s.lt, s.add
        P = s.Pd = {}; N = s.Nd = {}
        for i in range(n):
            for j in s.succ[i]:
                for k in s.succ[j]:
                    if k == i or lt[i][k] == -1: continue
                    a, b = lt[i][j], lt[j][k]
                    if a == 1 and b == 1:
                        v = s.new(); P[i,j,k] = v; N[i,j,k] = -v
                    else:
                        p = s.new(); q = s.new(); P[i,j,k] = p; N[i,j,k] = q
                        add(-p, a); add(-p, b); add(-q, a); add(-q, b); add(-p, -q); add(-a, -b, p, q)
        # same point -> same signs
        for i, h in s.eqp:
            e = (lt[i][h], lt[h][i])
            for X in (P, N):
                for j in range(n):
                    if j == i or j == h: continue
                    for k in range(n):
                        if k == i or k == h or k == j: continue
                        for f in (lambda y: (y,j,k), lambda y: (j,y,k), lambda y: (j,k,y)):
                            a, b = X.get(f(i), -1), X.get(f(h), -1)
                            if a != b: add(*e, -a, b); add(*e, -b, a)
    def P(s, i, j, k): return s.Pd.get((i,j,k), -1)
    def N(s, i, j, k): return s.Nd.get((i,j,k), -1)
    def ranks(s):
        n, lt, add = s.n, s.lt, s.add
        def mk(top):
            R = [[None]*n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i == j or lt[i][j] == -1: R[i][j] = [1]+[-1]*7
                    else:
                        R[i][j] = [1, lt[i][j]] + [s.new() for _ in range(2, top+1)] + [-1]*(7-top)
                        for r in range(1, top): add(-R[i][j][r+1], R[i][j][r])
            return R
        I, O, D, W = s.I, s.O, s.D, s.W = mk(5), mk(5), mk(4), mk(4)
        for i in range(n):
            for j in s.succ[i]:
                for r in range(2, 6): add(-I[i][j][r], -O[i][j][7-r])   # at most 5 cup edges
                for r in range(2, 5): add(-D[i][j][r], -W[i][j][6-r])   # at most 4 cap edges
        for (i,j,k), p in s.Pd.items():
            q = s.Nd[i,j,k]
            for t, A, B, C, E, ta, tc in ((p, I, O, D, W, 5, 4), (q, D, W, I, O, 4, 5)):
                Aij, Aik, Ajk, Bij, Bik, Bjk = A[i][j], A[i][k], A[j][k], B[i][j], B[i][k], B[j][k]
                for r in range(1, ta+1):
                    add(-t, -Aij[r], Ajk[r+1]); add(-t, -Bjk[r], Bij[r+1])
                    if r > 1: add(-t, -Aij[r], Aik[r]); add(-t, -Bjk[r], Bik[r])
                for r in range(2, tc+1):
                    add(-t, -C[i][k][r], C[i][j][r]); add(-t, -E[i][k][r], E[j][k][r])
        for i, h in s.eqp:
            e = (lt[i][h], lt[h][i])
            for R, top in ((I, 5), (O, 5), (D, 4), (W, 4)):
                for j in range(n):
                    if j == i or j == h: continue
                    for r in range(2, top+1):
                        for a, b in ((R[i][j][r], R[h][j][r]), (R[j][i][r], R[j][h][r])):
                            if a != b: add(*e, -a, b); add(*e, -b, a)
    def pins(s):
        # In[i][r][e]: some ambient edge into i has cup rank >= r and cap rank >= e.  Out: mirrored.
        n, lt, add = s.n, s.lt, s.add
        mk = lambda: [[[1]*6] + [[1] + [s.new() for _ in range(4)] + [-1] for _ in range(5)] + [[1]+[-1]*5] for _ in range(n)]
        In, Out = s.In, s.Out = mk(), mk()
        for X in (In, Out):
            for i in range(n):
                for r in range(1, 6):
                    for e in range(1, 5):
                        if r > 1: add(-X[i][r][e], X[i][r-1][e])
                        if e > 1: add(-X[i][r][e], X[i][r][e-1])
        for i in range(n):
            for r in range(1, 6):
                for e in range(1, 5): add(-In[i][r][e], -Out[i][6-r][5-e])
            for j in s.succ[i]:
                l = lt[i][j]
                for r in range(1, 6):
                    for e in range(1, 5):
                        add(-s.I[i][j][r], -s.D[i][j][e], In[j][r][e])
                        add(-s.O[i][j][r], -s.W[i][j][e], Out[i][r][e])
                        add(-In[i][r][e], -l, s.I[i][j][r+1], s.D[i][j][e+1])
                        add(-Out[j][r][e], -l, s.O[i][j][r+1], s.W[i][j][e+1])
                for r in range(1, 5): add(-s.I[i][j][r+1], In[i][r][1]); add(-s.O[i][j][r+1], Out[j][r][1])
                for e in range(1, 4): add(-s.D[i][j][e+1], In[i][1][e]); add(-s.W[i][j][e+1], Out[j][1][e])
                # edge fact and its mirror; Out[y][5][1] = y starts a six-cup, In[y][5][1] = y ends one
                for y in range(n):
                    if y != i and y != j:
                        add(-s.I[i][j][4], -lt[j][y], -Out[y][5][1], s.W[i][j][3])
                        add(-s.O[i][j][4], -lt[y][i], -In[y][5][1], s.D[i][j][3])
                add(-In[i][4][3], -l, -Out[j][5][1]); add(-Out[j][4][3], -l, -In[i][5][1])
        for i, h in s.eqp:
            for X in (In, Out):
                for r in range(1, 6):
                    for e in range(1, 5):
                        a, b = X[i][r][e], X[h][r][e]
                        add(lt[i][h], lt[h][i], -a, b); add(lt[i][h], lt[h][i], -b, a)
    def chains(s):
        """four-sign rule, and cup/cap chains with common endpoints"""
        n, lt, add = s.n, s.lt, s.add
        P, N = s.Pd, s.Nd
        U3, U4, A3 = {}, {}, {}
        for t in P: U3[t] = s.new(); U4[t] = s.new(); A3[t] = s.new()
        mk = lambda: [[s.new() if i != j and lt[i][j] != -1 else -1 for j in range(n)] for i in range(n)]
        u3, u4, u5, a3, a4 = s.u3, s.u4, s.u5, s.a3, s.a4 = mk(), mk(), mk(), mk(), mk()
        app = s.c.append
        for i in range(n):
            for j in s.succ[i]:
                add(-u5[i][j], u4[i][j]); add(-u4[i][j], u3[i][j]); add(-a4[i][j], a3[i][j])
                add(-u4[i][j], -a3[i][j]); add(-u3[i][j], -a4[i][j])
                add(-u5[i][j], s.Out[i][5][1]); add(-u5[i][j], s.In[j][5][1])
                add(-u4[i][j], s.Out[i][4][1]); add(-u4[i][j], s.In[j][4][1])
                for x in (u3, a3): add(-x[i][j], lt[i][j])
        for (i,j,k), p in P.items():
            add(-U3[i,j,k], u3[i][k]); add(-U4[i,j,k], u4[i][k]); add(-U4[i,j,k], U3[i,j,k]); add(-A3[i,j,k], a3[i][k])
            add(-u5[i][k], -N[i,j,k])
        for (i,j,k), p in P.items():
            q = N[i,j,k]; us, uf, as_ = U3[i,j,k], U4[i,j,k], A3[i,j,k]
            si = s.succs[i]; sj = s.succs[j]
            for l in s.succ[k]:
                if l not in si or l not in sj: continue
                p2, q2 = P[i,j,l], N[i,j,l]; p3, q3 = P[i,k,l], N[i,k,l]; p4, q4 = P[j,k,l], N[j,k,l]
                app(f"{-p} {-q2} {-p3} 0"); app(f"{-q} {-p2} {-q3} 0")
                app(f"{-p} {-q2} {-p4} 0"); app(f"{-q} {-p2} {-q4} 0")
                app(f"{-p} {-q3} {-p4} 0"); app(f"{-q} {-p3} {-q4} 0")
                app(f"{-p2} {-q3} {-p4} 0"); app(f"{-q2} {-p3} {-q4} 0")
                app(f"{-p} {-p4} {U3[i,k,l]} 0"); app(f"{-us} {-p4} {U4[i,k,l]} 0"); app(f"{-uf} {-p4} {u5[i][l]} 0")
                app(f"{-q} {-q4} {A3[i,k,l]} 0"); app(f"{-as_} {-q4} {a4[i][l]} 0")
        for i, h in s.eqp:
            e = (lt[i][h], lt[h][i])
            for R in (u3, u4, u5, a3, a4):
                for j in range(n):
                    if j == i or j == h: continue
                    for a, b in ((R[i][j], R[h][j]), (R[j][i], R[j][h])):
                        if a != b: add(*e, -a, b); add(*e, -b, a)
        s.U3, s.U4, s.A3 = U3, U4, A3
    # ---- labels: L uses In, R uses Out; digit1 = height of column 1, digit2 = height of column 2
    LABS = [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3)]
    def same(s, X, x, y, sel=1):
        """sel -> labels of x and y agree"""
        for r in (1, 2):
            for e in range(1, 5): s.add(-sel, -X[x][r][e], X[y][r][e]); s.add(-sel, X[x][r][e], -X[y][r][e])
        R = s.I if X is s.In else s.O
        s.add(-sel, -s.lt[x][y], R[x][y][3]); s.add(-sel, -s.lt[y][x], R[y][x][3])   # equal labels force rank 3
    def differ(s, X, x, y, cond=1):
        """cond -> labels of x and y differ (both have digits in 1..3)"""
        v = []
        for r in (1, 2):
            for e in range(2, 4):
                a, b = X[x][r][e], X[y][r][e]; d = s.new(); v.append(d)
                s.add(-d, a, b); s.add(-d, -a, -b)
        s.add(-cond, *v)
    def is_lab(s, X, x, lab):
        """literals whose conjunction says label(x)=lab"""
        h, A = lab
        return [X[x][1][h], -X[x][1][h+1], X[x][2][A], -X[x][2][A+1]]
    def write(s, f):
        with open(f, "w") as g:
            g.write(f"p cnf {s.nv} {len(s.c)}\n"); g.write("\n".join(s.c)); g.write("\n")

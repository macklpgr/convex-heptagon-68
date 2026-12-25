"""Configurations of the ledger rows, from proof.md."""
import itertools
from enc import Enc

class Conf:
    def __init__(s): s.names=[]; s.lts=[]; s.les=[]; s.dist=[]; s.pos=[]; s.neg=[]; s.st=[]; s.en=[]; s.post=[]; s.info=[]
    def nm(s, t): s.names.append(t); return len(s.names)-1
    def six(s, v):
        """v = six names forming a live six-cup in this order"""
        for a, b in zip(v, v[1:]): s.lts.append((a, b))
        s.pos += list(itertools.combinations(v, 3)); s.st.append(v[0]); s.en.append(v[5])
        s.post.append(lambda E: E.add(E.u5[v[0]][v[5]]))
    def cup_to(s, t, end, whole):   # live six-cup ending at an existing name; returns new names
        if whole:
            v = [s.nm(f"{t}{i}") for i in range(5)]; s.six(v+[end]); return v
        p = s.nm(t+"4"); s.lts.append((p, end)); s.en.append(end)
        s.post.append(lambda E: E.add(E.I[p][end][5])); return [p]
    def cup_from(s, t, start, whole):
        if whole:
            v = [s.nm(f"{t}{i}") for i in range(1, 6)]; s.six([start]+v); return v
        p = s.nm(t+"1"); s.lts.append((start, p)); s.st.append(start)
        s.post.append(lambda E: E.add(E.O[start][p][5])); return [p]
    def frame(s, t, kind, whole=False, pensec=False, mid=False, xp=False):
        """returns dict; 'live' = names live just before this move, 'keep' rules applied by later()"""
        x, q, y, p = [s.nm(t+z) for z in "xqyp"]
        s.st += [x, y]; s.en += [q, p]; live = [x, q, y, p]
        f = dict(kind=kind, x=x, q=q, y=y, p=p, t=t)
        s.post.append(lambda E: (E.same(E.In, x, y), E.same(E.Out, q, p)))
        if kind == 'a':
            s.lts += [(x, q), (q, y), (y, p)]; s.pos += [(x,q,y), (x,q,p), (x,y,p), (q,y,p)]
            if whole or pensec: live += s.cup_to(t+"Z", q, whole) + s.cup_from(t+"F", y, whole)
            if xp: live += s.cup_to(t+"P", p, True) + s.cup_from(t+"X", x, True)
        if kind == 'b':
            s.lts += [(x, q), (q, y), (q, p)]
            if mid or whole: v = [s.nm(f"{t}M{i}") for i in range(1, 5)]; s.six([x]+v+[q]); live += v
            else: s.post.append(lambda E: E.add(E.u5[x][q]))
            if whole or pensec:
                new = s.cup_to(t+"Z", p, whole) + s.cup_from(t+"F", y, whole)
                s.lts += [(q, i) for i in new]; live += new      # surviving cups are strictly right of q
        if kind == 'c':
            s.lts += [(q, y), (x, y), (y, p)]
            if mid or whole: v = [s.nm(f"{t}M{i}") for i in range(1, 5)]; s.six([y]+v+[p]); live += v
            else: s.post.append(lambda E: E.add(E.u5[y][p]))
            if whole or pensec:
                new = s.cup_to(t+"Z", q, whole) + s.cup_from(t+"F", x, whole)
                s.lts += [(i, y) for i in new]; live += new
        f['live'] = live; return f
    def later(s, f, own, lat, st, en, final):
        """f: frame; own: its live names; lat: names live strictly after it (their start/end roles st,en)"""
        x, q, y, p = f['x'], f['q'], f['y'], f['p']; al = list(dict.fromkeys(own+lat))
        if f['kind'] == 'a':
            for i in al:                                  # x,p are the extreme live points, all on or below the chord
                if i not in (x, p):
                    s.les += [(x, i), (i, p)]
                    s.post.append(lambda E, i=i: E.add(-E.lt[x][i], -E.lt[i][p], E.P(x, i, p)))
            for i in lat: s.lts.append((x, i))            # x is deleted
            if not final:
                def g(E):
                    X, Y = E.In[x][2][3], E.Out[p][2][3]
                    E.add(-X, -Y)                          # both labels 33 and nonempty survivors: free move
                    for i in lat: E.add(-X, E.lt[i][p]); E.add(-Y, E.lt[i][p])   # x and p both deleted
                    for i in en: E.differ(E.Out, i, p, X)   # R(p) has disappeared
                    for i in st: E.differ(E.In, i, x, Y)    # L(x) has disappeared
                s.post.append(g)
        H = {'b': q, 'c': y}.get(f['kind'])
        if H is not None:
            s.lts += [((H, i) if f['kind'] == 'b' else (i, H)) for i in lat]
            s.post.append(lambda E: s.corner(E, H, al))
    @staticmethod
    def corner(E, H, al):
        for i in al:
            for j in al:
                if i != j and i != H and j != H and E.lt[i][H] != -1 and E.lt[H][j] != -1:
                    E.add(-E.lt[i][H], -E.lt[H][j], E.N(i, H, j))
    def build(s):
        E = Enc(len(s.names), s.lts, s.les, s.dist)
        for t in s.pos: E.add(E.P(*t))
        for a in set(s.st): E.add(E.Out[a][5][1]); E.add(E.In[a][2][1])    # six-cup start, second digit positive
        for a in set(s.en): E.add(E.In[a][5][1]); E.add(E.Out[a][2][1])
        for g in s.post: g(E)
        return E

def events(c, word, wholes, pensec, mid, xp=False):
    """returns frames and, per frame, the roles added by it"""
    F = []
    for t, k in enumerate(word):
        a, b = len(c.st), len(c.en)
        f = c.frame(f"{t}{k}", k, whole=wholes[t], pensec=pensec, mid=mid, xp=xp)
        f['st'], f['en'] = list(dict.fromkeys(c.st[a:])), list(dict.fromkeys(c.en[b:])); F.append(f)
    return F
def link(c, F, extra, est, een):
    for t, f in enumerate(F):
        lat = [i for g in F[t+1:] for i in g['live']] + extra
        st = [i for g in F[t+1:] for i in g['st']] + est; en = [i for g in F[t+1:] for i in g['en']] + een
        c.later(f, f['live'], lat, st, en, final=(t == len(F)-1 and not extra))

def rowP(word, mode, **o):
    c = Conf(); n = len(word)
    w = [t == n-1 or (mode & 4 and t == n-2) for t in range(n)]
    F = events(c, word, w, bool(mode & 1), bool(mode & 2), **o); link(c, F, [], [], []); return c

def rowS(word, slots, mode, allwhole=False, wholes=None):
    c = Conf(); F = events(c, word, wholes or [False]*len(word), bool(mode & 1), bool(mode & 2))
    a, b = len(c.st), len(c.en); H = c.nm("H"); L = []; R = []; ends = []
    for i, r in enumerate(slots or "-"):
        if i == 0 or allwhole or mode & 4:
            l = [c.nm(f"l{i}{z}") for z in range(6)]; m = [c.nm(f"r{i}{z}") for z in range(6)]; c.six(l); c.six(m)
            ends.append((l[0], m[0]) if r == 'l' else (l[5], m[5]))
        else:
            l = [c.nm(f"l{i}{r}")]; m = [c.nm(f"r{i}{r}")]; (c.st if r == 'l' else c.en).extend([l[0], m[0]]); ends.append((l[0], m[0]))
        L += l; R += m
    c.lts += [(i, H) for i in L] + [(H, i) for i in R]
    def g(E):
        c.corner(E, H, L+R+[H])
        for (u, v), r in zip(ends, slots): E.same(E.In if r == 'l' else E.Out, u, v)
        for i in range(len(slots)):
            for j in range(i):
                if slots[i] == slots[j]: E.differ(E.In if slots[i] == 'l' else E.Out, ends[i][0], ends[j][0])
    c.post.append(g)
    link(c, F, L+R+[H], list(dict.fromkeys(c.st[a:])), list(dict.fromkeys(c.en[b:]))); return c

def rowT(k, l, hc, limit, word="", mode=0, dflag=False, cycle=None, wholes=None):
    c = Conf(); F = events(c, word, wholes or [False]*len(word), bool(mode & 1), bool(mode & 2))
    a, b = len(c.st), len(c.en); H = c.nm("H")
    L = [[c.nm(f"l{i}{z}") for z in "abczpe"] for i in range(k)]; R = [[c.nm(f"r{i}{z}") for z in "123456"] for i in range(l)]
    for v in L+R: c.six(v)
    allL = sum(L, []); allR = sum(R, [])
    # a path = (six names from the outside towards H)
    for S in (L, [v[::-1] for v in R]):
        left = S is L
        for i in range(len(S)):
            for j in range(i):
                u, v = S[j], S[i]            # u is the outer one: outer ends are distinct, index paths by them
                c.lts.append((u[0], v[0]) if left else (v[0], u[0]))
                c.dist += [(u[5], v[5]), (u[4], v[4])]
                def g(E, u=u, v=v, left=left):
                    before = (lambda s, t: E.lt[s][t]) if left else (lambda s, t: E.lt[t][s])
                    N = E.N if left else (lambda s, t, w: E.N(w, t, s))
                    X = E.In if left else E.Out
                    E.add(-before(u[4], v[4]), before(u[5], v[5])); E.add(before(u[4], v[4]), -before(u[5], v[5]))
                    E.add(-X[u[0]][1][3], -X[v[0]][1][3], before(u[1], v[1]))        # high outer ends: seconds sorted
                    for m in range(1, 5):
                        E.add(E.lt[u[m]][v[m]], E.lt[v[m]][u[m]], N(u[m-1], u[m], v[m+1]), N(v[m-1], v[m], u[m+1]))
                c.post.append(g)
    ext = []
    if hc == 1: ext = c.cup_to("x", H, True)
    if hc == 2: ext = c.cup_from("x", H, True)
    c.lts += [(i, H) for i in allL] + [(H, i) for i in allR]
    live = allL+allR+ext+[H]
    S = [v[0] for v in L+R] + ([ext[0]] if hc == 1 else [H] if hc == 2 else [])
    T = [v[5] for v in L+R] + ([H] if hc == 1 else [ext[4]] if hc == 2 else [])
    drop = [i for i in range(k+l) if (k if i < k else l) >= 2]
    def g(E):
        c.corner(E, H, live)
        M = []
        for X, Q, side in ((E.In, S, 0), (E.Out, T, 1)):
            ind = []
            for x in Q:
                row = []
                for lab in E.LABS:
                    v = E.new(); lits = E.is_lab(X, x, lab); row.append(v)
                    for z in lits: E.add(-v, z)
                    E.add(v, *[-z for z in lits])
                ind.append(row)
            mk = []
            for t in range(6):
                m = E.new(); mk.append(m)
                for r in ind: E.add(-r[t], m)
                E.add(-m, *[r[t] for r in ind])
            M += mk
            if dflag:
                for i in drop:
                    for t in range(6): E.add(-ind[i][t], *[ind[j][t] for j in range(len(Q)) if j != i])
            if cycle:
                rg = range(k) if cycle == 'L' else range(k, k+l)
                for t in range(6):
                    for i in rg: E.add(-ind[i][t], *[ind[j][t] for j in rg if j != i])
                    for z in itertools.combinations(rg, 3): E.add(*[-ind[i][t] for i in z])
            for i in range(len(Q)):
                for j in range(i):
                    for t in range(6):     # equal labels force rank 3 (either order)
                        for u, v in ((Q[i], Q[j]), (Q[j], Q[i])):
                            E.add(-ind[i][t], -ind[j][t], -E.lt[u][v], (E.I if side == 0 else E.O)[u][v][3])
        if limit < 12:
            for z in itertools.combinations(M, limit+1): E.add(*[-m for m in z])
            if dflag:
                for z in itertools.combinations(M, 12-limit+1): E.add(*z)
    c.post.append(g)
    link(c, F, live, list(dict.fromkeys(c.st[a:])), list(dict.fromkeys(c.en[b:]))); return c

def row(fam, key, mode=None, **o):
    m = int(key[0]) if mode is None else mode
    if fam == 'P': return rowP(key[1:], m, **o)
    if fam == 'S': w, sl, _ = key[1:].split('_', 1)[0], key[1:].split('_', 1)[1].strip('_'), 0; return rowS(w, sl, m, **o)
    body, _, fl = key.partition('+'); k, l, h = int(body[1]), int(body[2]), int(body[3]); lim = ord(body[4])-48
    lim += o.pop('raise_', 0)
    return rowT(k, l, h, lim, body[5:], m, dflag='d' in fl, cycle=fl if fam == 'C' else None, **o)

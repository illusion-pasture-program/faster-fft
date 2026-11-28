"""SAT search for short linear straight-line programs computing a scaled
Walsh-Hadamard matrix  D1 * H_m * D2  (D1, D2 diagonal, entries +-2^k).

Cost model (Alman-Rao): each add, sub, or multiply/divide by 2 costs 1.
Negation is free (every node is only defined up to sign).

Gates:  ADD  v_k = v_i + v_j   (i <= j < k; i == j is a doubling)
        SUB  v_k = v_i - v_j
        HALF v_k = v_i / 2      (exact)

Inputs are F * e_y with F = 2^f, so that halving stays integral.
Values are W-bit two's-complement integers (modular); every model is
re-checked exactly, so a wrap-around can only cause a rejected model.

The search is untrusted: anything it finds is re-verified in verify() and
later in Lean.

usage: python slp_sat.py m B [--W 5] [--f 1] [--emax 3] [--dmax 2]
                             [--nohalf] [--solver cadical153] [--seed 0]
"""
import argparse
import itertools
import json
import sys
import time
from fractions import Fraction

from pysat.solvers import Solver


def hadamard(m):
    return [[-1 if bin(x & y).count("1") & 1 else 1 for y in range(m)] for x in range(m)]


class Enc:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def var(self):
        self.n += 1
        return self.n

    def vars(self, k):
        return [self.var() for _ in range(k)]

    def add(self, c):
        self.clauses.append(c)

    def exactly_one(self, xs):
        self.add(list(xs))
        for a, b in itertools.combinations(xs, 2):
            self.add([-a, -b])

    def xor3(self, o, a, b, c, cond=()):
        """cond -> (o <-> a^b^c)"""
        pre = [-x for x in cond]
        for sa, sb, sc in itertools.product((1, -1), repeat=3):
            par = (sa < 0) ^ (sb < 0) ^ (sc < 0)
            # assignment a=(sa>0)... ; clause forbids the wrong o
            val = (sa > 0) ^ (sb > 0) ^ (sc > 0)
            self.add(pre + [-sa * a, -sb * b, -sc * c, o if val else -o])

    def maj(self, o, a, b, c):
        self.add([-a, -b, o]); self.add([-a, -c, o]); self.add([-b, -c, o])
        self.add([a, b, -o]); self.add([a, c, -o]); self.add([b, c, -o])


def build(m, B, W, f, emax, dmax, allow_half, symbreak=True):
    H = hadamard(m)
    E = Enc()
    N = m + B
    # node value bits V[k][y][b]
    V = [[E.vars(W) for _ in range(m)] for _ in range(N)]
    # inputs: F * e_y
    F = 1 << f
    for k in range(m):
        for y in range(m):
            val = F if y == k else 0
            for b in range(W):
                E.add([V[k][y][b] if (val >> b) & 1 else -V[k][y][b]])
    gates = []
    for k in range(m, N):
        s1 = E.vars(k)           # operand i
        s2 = E.vars(k)           # operand j
        E.exactly_one(s1)
        E.exactly_one(s2)
        isub = E.var()
        ihalf = E.var()
        if not allow_half:
            E.add([-ihalf])
        E.add([-ihalf, -isub])
        # i <= j  (for HALF, force j == i to kill symmetry)
        for i in range(k):
            for j in range(i):
                E.add([-s1[i], -s2[j]])
            for j in range(k):
                if j != i:
                    E.add([-ihalf, -s1[i], -s2[j]])
            # x - x = 0 is useless
            E.add([-isub, -s1[i], -s2[i]])
        A = [E.vars(W) for _ in range(m)]
        Bv = [E.vars(W) for _ in range(m)]
        for i in range(k):
            for y in range(m):
                for b in range(W):
                    E.add([-s1[i], -A[y][b], V[i][y][b]])
                    E.add([-s1[i], A[y][b], -V[i][y][b]])
                    E.add([-s2[i], -Bv[y][b], V[i][y][b]])
                    E.add([-s2[i], Bv[y][b], -V[i][y][b]])
        for y in range(m):
            carry = isub
            for b in range(W):
                bx = E.var()     # Bv ^ isub
                E.add([-bx, Bv[y][b], isub]); E.add([-bx, -Bv[y][b], -isub])
                E.add([bx, -Bv[y][b], isub]); E.add([bx, Bv[y][b], -isub])
                E.xor3(V[k][y][b], A[y][b], bx, carry, cond=[-ihalf])
                if b + 1 < W:
                    nc = E.var()
                    E.maj(nc, A[y][b], bx, carry)
                    carry = nc
            # HALF: A = 2 * V[k]  (arithmetic)
            E.add([-ihalf, -A[y][0]])
            for b in range(1, W):
                E.add([-ihalf, -A[y][b], V[k][y][b - 1]])
                E.add([-ihalf, A[y][b], -V[k][y][b - 1]])
            E.add([-ihalf, -A[y][W - 1], V[k][y][W - 1]])
            E.add([-ihalf, A[y][W - 1], -V[k][y][W - 1]])
        gates.append((s1, s2, isub, ihalf))
    # symmetry breaking: if gate k does not use gate k-1, then its larger
    # operand index j must be >= that of gate k-1 (independent gates sorted)
    if symbreak:
        for g in range(1, B):
            k = m + g
            s1, s2, _, _ = gates[g]
            p1, p2, _, _ = gates[g - 1]
            for j in range(k - 1):          # gate k has j (and so i<=j) < k-1
                for jp in range(j + 1, k - 1):
                    E.add([-s2[j], -p2[jp]])
    # every gate except outputs must be used: skipped (outputs chosen freely)
    # targets
    Ex = [E.vars(emax + 1) for _ in range(m)]      # e = f + A_x in [0, emax]
    Dy = [E.vars(dmax + 1) for _ in range(m)]
    sg = E.vars(m)
    for x in range(m):
        E.exactly_one(Ex[x])
        E.exactly_one(Dy[x])
    # normalisation: some column has delta 0
    E.add([Dy[y][0] for y in range(m)])
    T = [[E.vars(W) for _ in range(m)] for _ in range(m)]
    for x in range(m):
        for y in range(m):
            for e in range(emax + 1):
                for d in range(dmax + 1):
                    if e + d > W - 2:
                        E.add([-Ex[x][e], -Dy[y][d]])
                        continue
                    for neg in (0, 1):
                        val = H[x][y] * (1 << (e + d)) * (-1 if neg else 1)
                        val &= (1 << W) - 1
                        pre = [-Ex[x][e], -Dy[y][d], sg[x] if not neg else -sg[x]]
                        # neg=1 <-> sg[x] true
                        pre = [-Ex[x][e], -Dy[y][d], (-sg[x] if neg else sg[x])]
                        for b in range(W):
                            E.add(pre + [T[x][y][b] if (val >> b) & 1 else -T[x][y][b]])
    out = [E.vars(B) for _ in range(m)]
    for x in range(m):
        E.add(list(out[x]))
        for g in range(B):
            k = m + g
            for y in range(m):
                for b in range(W):
                    E.add([-out[x][g], -T[x][y][b], V[k][y][b]])
                    E.add([-out[x][g], T[x][y][b], -V[k][y][b]])
    # the last gate must be an output
    E.add([out[x][B - 1] for x in range(m)])
    return E, dict(gates=gates, out=out, Ex=Ex, Dy=Dy, sg=sg)


def decode(model, meta, m, B):
    pos = set(v for v in model if v > 0)
    prog = []
    for g, (s1, s2, isub, ihalf) in enumerate(meta["gates"]):
        i = next(i for i, v in enumerate(s1) if v in pos)
        j = next(j for j, v in enumerate(s2) if v in pos)
        op = "half" if ihalf in pos else ("sub" if isub in pos else "add")
        prog.append([op, i, j])
    outs = [m + next(g for g, v in enumerate(meta["out"][x]) if v in pos) for x in range(m)]
    return prog, outs


def evaluate(m, prog):
    """Exact evaluation: rows of the matrix computed at every node (inputs = e_y)."""
    vals = [[Fraction(int(y == k)) for y in range(m)] for k in range(m)]
    for op, i, j in prog:
        if op == "add":
            vals.append([a + b for a, b in zip(vals[i], vals[j])])
        elif op == "sub":
            vals.append([a - b for a, b in zip(vals[i], vals[j])])
        elif op == "half":
            vals.append([a / 2 for a in vals[i]])
        elif op == "dbl":
            vals.append([a * 2 for a in vals[i]])
        else:
            raise ValueError(op)
    return vals


def verify(m, prog, outs):
    """Check that rows outs form D1 * H_m * D2 for diagonal D1, D2 (any nonzero
    rationals). Returns (ok, d1, d2)."""
    H = hadamard(m)
    vals = evaluate(m, prog)
    M = [vals[o] for o in outs]
    if any(M[0][y] == 0 for y in range(m)):
        return False, None, None
    d2 = [M[0][y] / H[0][y] for y in range(m)]          # take d1[0] = 1
    d1 = []
    for x in range(m):
        r = M[x][0] / (H[x][0] * d2[0])
        if r == 0:
            return False, None, None
        d1.append(r)
    for x in range(m):
        for y in range(m):
            if M[x][y] != d1[x] * H[x][y] * d2[y]:
                return False, None, None
    return True, d1, d2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("B", type=int)
    ap.add_argument("--W", type=int, default=5)
    ap.add_argument("--f", type=int, default=1)
    ap.add_argument("--emax", type=int, default=3)
    ap.add_argument("--dmax", type=int, default=2)
    ap.add_argument("--nohalf", action="store_true")
    ap.add_argument("--nosym", action="store_true")
    ap.add_argument("--exact", action="store_true", help="no scaling: D1 = D2 = I")
    ap.add_argument("--solver", default="cadical153")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    t0 = time.time()
    E, meta = build(a.m, a.B, a.W, a.f, a.emax, a.dmax, not a.nohalf, not a.nosym)
    if a.exact:
        for x in range(a.m):
            E.add([meta["Ex"][x][a.f]])
            E.add([meta["Dy"][x][0]])
    print(f"vars={E.n} clauses={len(E.clauses)} build={time.time()-t0:.1f}s", flush=True)
    with Solver(name=a.solver, bootstrap_with=E.clauses) as S:
        while True:
            ok = S.solve()
            print(f"result={'SAT' if ok else 'UNSAT'} t={time.time()-t0:.1f}s", flush=True)
            if not ok:
                return 1
            model = S.get_model()
            prog, outs = decode(model, meta, a.m, a.B)
            good, d1, d2 = verify(a.m, prog, outs)
            if good:
                res = dict(m=a.m, cost=len(prog), prog=prog, outs=outs,
                           d1=[str(x) for x in d1], d2=[str(x) for x in d2])
                print(json.dumps(res))
                if a.out:
                    with open(a.out, "w") as fh:
                        json.dump(res, fh)
                return 0
            print("model failed exact check (wrap-around); blocking", flush=True)
            sel = []
            for (s1, s2, isub, ihalf) in meta["gates"]:
                for v in list(s1) + list(s2) + [isub, ihalf]:
                    sel.append(-v if model[v - 1] > 0 else v)
            S.add_clause(sel)


if __name__ == "__main__":
    sys.exit(main())

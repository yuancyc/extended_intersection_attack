# ============================================================
#  snova_hilbert_series.sage
#
#  SNOVA in its base-field (F_q) equivalence, and the Hilbert series of
#  the reduced system of the extended intersection attack:
#      prediction  vs  exact measurement
#
#  The first part runs a few UOV instances (symmetric forms, m = o) with
#  t = 2, 3, 4 over F_16 / F_256; the second part runs the SNOVA ones.
#
#  --------------------------------------------------------------------
#  1. The F_q equivalence
#  --------------------------------------------------------------------
#  An SNOVA instance (v, o, q, l, r, m1, m2) is, over F_q, a UOV instance
#  with parameters (l*v, l*o, q, l^2*m1):
#      ln = l(v+o) variables,  lo oil variables,
#      m = l^2*m1 public quadratic forms P_1, ..., P_m
#  whose ln x ln matrices are built from l x l blocks over F_q:
#      P = T^T [F] T,   then  (I (x) S)^s P (I (x) S)^tau,  0 <= s,tau < l,
#  with S an irreducible l x l matrix over F_q (so F_q[S] = GF(q^l)) and F
#  having a zero oil-oil block.  This is the construction of
#  snova_toy_independence.sage, and it is what produces the rank deficit
#  t*l (instead of t) that the paper measures for SNOVA.
#
#  --------------------------------------------------------------------
#  2. The reduced system
#  --------------------------------------------------------------------
#  With t = l+1 blocks y_0, ..., y_l in F_q^{ln} and the linear relation
#      y_0 = W_1^{-1} W_2 y_1 + W_1^{-1} S W_2 y_2 + ... + W_1^{-1} S^{l-1} W_2 y_l
#  (A_p = W_1^{-1} S^{p-1} W_2), the attack writes down every ordered pair
#      y_i^T P_k y_j = 0,   0 <= i, j <= l,  1 <= k <= m,
#  i.e. t^2 m relations in the (t-1) ln = l^2 n variables z = [y_1,...,y_l].
#  Their coefficient matrix has rank
#      M = t^2 m - t l        (deficit t*l, not t: the pairs are ordered)
#  When t reaches the critical value s = min{t : t*lo > lv} the attack also
#  imposes the s*lo-lv-1 linear constraints of Table 1, so the system is cut
#  to a generic linear section with N = (s-1)ln - (s*lo-lv-1) variables; the
#  script does that too.  The prediction is the semi-regular series
#      p_d = [z^d] (1-z^2)^M / (1-z)^(N+1),   N = l^2 n,
#      D   = min { d : p_d <= 0 } ,           existing only when M > N.
#
#  --------------------------------------------------------------------
#  3. The measurement
#  --------------------------------------------------------------------
#  p_d is the predicted dimension of the degree <= d part of
#  F_q[z]/<reduced system>; the script computes the exact value from the
#  rank of the degree-d Macaulay matrix (no Groebner basis) and compares
#  coefficient by coefficient.  Since all relations are homogeneous of
#  degree 2, the first degree where prediction and measurement can differ
#  is d = 3, and the gap there is exactly the number of linear syzygies.
#
#  Usage:  sage snova_hilbert_series.sage
#          (UOV part ~2 min; SNOVA part ~20-40 min and peaks near 2 GB; drop the last
#           one or two rows of CASES to shorten it)
# ============================================================

from sage.all import *
import time

# ---------------------------------------------------------------
#  prediction (pure arithmetic)
# ---------------------------------------------------------------
import math

_comb = {}


def binom(n, k):
    n = int(n)
    k = int(k)
    if k < 0 or n < 0 or k > n:
        return 0
    k = min(k, n - k)
    key = (n, k)
    v = _comb.get(key)
    if v is None:
        v = math.comb(n, k)
        _comb[key] = v
    return v


def nmono(n, d):
    return binom(n + d - 1, d)


def hilbert_coeff(M, N, d):
    """[z^d] (1-z^2)^M (1-z)^-(N+1): predicted dim of the degree <= d part."""
    tot = 0
    for i in range(0, min(M, d // 2) + 1):
        tot += (-1) ** i * binom(M, i) * binom(N + d - 2 * i, N)
    return tot


def degree_of_regularity(M, N, cap=None):
    if M <= N:
        return None
    if cap is None:
        cap = min(2 * M + 4, 20000)
    for d in range(0, cap + 1):
        if hilbert_coeff(M, N, d) <= 0:
            return d
    return None


def degree_of_regularity_hf(M, N, cap=None):
    """First d with [z^d](1-z^2)^M/(1-z)^N <= 0 (the Hilbert-function one).

    This is at most degree_of_regularity(M, N); the two differ because the
    FXL series carries one extra factor 1/(1-z)."""
    if M <= N:
        return None
    if cap is None:
        cap = min(2 * M + 4, 20000)
    for d in range(0, cap + 1):
        tot = 0
        for i in range(0, min(M, d // 2) + 1):
            tot += (-1) ** i * binom(M, i) * binom(N + d - 2 * i - 1, N - 1)
        if tot <= 0:
            return d
    return None


def predicted_series(M, N, dmax):
    """(cumulative p_0..p_dmax, per-degree HF_0..HF_dmax)."""
    hf = []
    for d in range(dmax + 1):
        tot = 0
        for i in range(0, min(M, d // 2) + 1):
            tot += (-1) ** i * binom(M, i) * binom(N + d - 2 * i - 1, N - 1)
        hf.append(tot)
    cum = []
    s = 0
    for x in hf:
        s += x
        cum.append(s)
    return cum, hf


# ---------------------------------------------------------------
#  SNOVA block construction over F_q
# ---------------------------------------------------------------
def bound_s(V, O):
    """Critical image count s = min{ t : t*O > V }."""
    return V // O + 1 if V % O == 0 else (V + O - 1) // O


def mat_to_quad(Y, N):
    """Coefficient dict of z^T Y z over N variables (diagonal + off-diagonal)."""
    d = {}
    for a in range(N):
        c = Y[a, a]
        if c != 0:
            e = [0] * N
            e[a] = 2
            k = tuple(e)
            d[k] = d.get(k, 0) + c
        for b in range(a + 1, N):
            c = Y[a, b] + Y[b, a]
            if c != 0:
                e = [0] * N
                e[a] = 1
                e[b] = 1
                k = tuple(e)
                d[k] = d.get(k, 0) + c
    return {k: c for k, c in d.items() if c != 0}


def block_mat_create(nrows, ncols, Z):
    return [[Z for _ in range(ncols)] for _ in range(nrows)]


def block_transpose(M):
    nrows, ncols = len(M), len(M[0])
    R = block_mat_create(ncols, nrows, M[0][0].parent().zero())
    for j in range(nrows):
        for k in range(ncols):
            R[k][j] = M[j][k]
    return R


def block_mul(A, B):
    ni, nj, nk = len(A), len(A[0]), len(B[0])
    Z = A[0][0].parent().zero()
    C = block_mat_create(ni, nk, Z)
    for i in range(ni):
        for k in range(nk):
            acc = Z
            for j in range(nj):
                acc += A[i][j] * B[j][k]
            C[i][k] = acc
    return C


def block_to_full(block_mat, Fq, ell):
    R, C = len(block_mat), len(block_mat[0])
    full = matrix(Fq, R * ell, C * ell)
    for j in range(R):
        for k in range(C):
            blk = block_mat[j][k]
            for r in range(ell):
                for c in range(ell):
                    full[ell * j + r, ell * k + c] = blk[r, c]
    return full


def sn_full_mul_left(S_pow, M_in, ell, n):
    M = M_in.__copy__()
    for i in range(n):
        rs = slice(ell * i, ell * (i + 1))
        M[rs, :] = S_pow * M_in[rs, :]
    return M


def sn_full_mul_right(M_in, S_pow, ell, n):
    M = M_in.__copy__()
    for j in range(n):
        cs = slice(ell * j, ell * (j + 1))
        M[:, cs] = M_in[:, cs] * S_pow
    return M


def build_snova(Fq, v, o, ell, seed=None):
    """Reduced system of the extended attack on an SNOVA F_q instance.

    Returns a dict with the number of variables N = l^2 n, the number of
    relations rels = t^2 m, the measured rank M, the polynomials (dicts
    exp -> coeff over the N variables) and the deficit.
    """
    if seed is not None:
        set_random_seed(seed)
    Iell = identity_matrix(Fq, ell)
    Zell = zero_matrix(Fq, ell)
    n = v + o
    ln = ell * n
    t = ell + 1

    S = None
    while S is None:                      # irreducible symmetric l x l
        E = matrix(Fq, ell, ell)
        for i in range(ell):
            for j in range(i, ell):
                c = Fq.random_element()
                E[i, j] = c
                E[j, i] = c
        if E.charpoly().is_irreducible():
            S = E
    S_pows = [identity_matrix(Fq, ell)]
    cur = S
    for _ in range(1, ell):
        S_pows.append(cur)
        cur = cur * S

    def random_FqS_element(nonzero=False):
        while True:
            coeffs = [Fq.random_element() for _ in range(ell)]
            Mx = sum(coeffs[i] * S_pows[i] for i in range(ell))
            if not nonzero or not Mx.is_zero():
                return Mx

    m = o                                 # m1 = o, so m = l^2 o
    F_private = []
    for _ in range(m):
        Fi = block_mat_create(n, n, Zell)
        for j in range(n):
            for k in range(n):
                if j >= v and k >= v:
                    Fi[j][k] = Zell
                else:
                    Fi[j][k] = random_matrix(Fq, ell, ell)
        F_private.append(Fi)

    Tblock = block_mat_create(n, n, Zell)
    for j in range(n):
        Tblock[j][j] = Iell
    for j in range(v):
        for k in range(o):
            Tblock[j][v + k] = random_FqS_element(nonzero=True)

    Tt = block_transpose(Tblock)
    P_public = [block_mul(block_mul(Tt, Fi), Tblock) for Fi in F_private]

    pub = []
    for k in range(m):
        Pk = block_to_full(P_public[k], Fq, ell)
        for s in range(ell):
            left = Pk if s == 0 else sn_full_mul_left(S_pows[s], Pk, ell, n)
            for tau in range(ell):
                pub.append(left if tau == 0
                           else sn_full_mul_right(left, S_pows[tau], ell, n))

    # V = span of the expanded public matrices, basis as matrices
    V_mat = matrix(Fq, [mat_to_vec(Mx) for Mx in pub])
    V_basis = []
    for bv in V_mat.row_space().basis():
        Mx = matrix(Fq, ln, ln)
        for i in range(ln):
            for j in range(ln):
                Mx[i, j] = bv[i * ln + j]
        V_basis.append(Mx)

    def pick_invertible(basis, size, tries=500):
        for _ in range(tries):
            W = zero_matrix(Fq, size, size)
            for b in basis:
                c = Fq.random_element()
                if c != 0:
                    W += c * b
            if W.rank() == size:
                return W
        return None

    W1 = pick_invertible(V_basis, ln)
    W2 = pick_invertible(V_basis, ln)
    if W1 is None or W2 is None:
        return None
    W1i = W1.inverse()
    A = []
    for p in range(1, ell + 1):
        A.append(W1i * W2 if p == 1
                 else W1i * sn_full_mul_left(S_pows[p - 1], W2, ell, n))

    N = ell * ln

    def add_bilin(Y, u, vv, X):
        """Add z_u^T X z_v to the dense matrix Y of the quadratic form."""
        bu, bv = u * ln, vv * ln
        for a in range(ln):
            for b in range(ln):
                c = X[a, b]
                if c != 0:
                    Y[bu + a, bv + b] += c

    forms = []
    for Mx in pub:
        for i in range(t):
            for j in range(t):
                Y = zero_matrix(Fq, N, N)
                if i >= 1 and j >= 1:
                    add_bilin(Y, i - 1, j - 1, Mx)
                elif i == 0 and j >= 1:
                    for p in range(1, t):
                        add_bilin(Y, p - 1, j - 1, A[p - 1].transpose() * Mx)
                elif i >= 1 and j == 0:
                    for q in range(1, t):
                        add_bilin(Y, i - 1, q - 1, Mx * A[q - 1])
                else:
                    for p in range(1, t):
                        ApT_M = A[p - 1].transpose() * Mx
                        for q in range(1, t):
                            add_bilin(Y, p - 1, q - 1, ApT_M * A[q - 1])
                forms.append(Y)

    # at t = s impose the so-v-1 linear constraints of Table 1: a generic
    # linear section to (s-1)ln - (s*lo - lv - 1) variables
    s = bound_s(ell * v, ell * o)
    if t == s:
        N1 = (s - 1) * ln - (s * ell * o - ell * v - 1)
        if N1 < N:
            P = None
            for _ in range(100):
                Q = random_matrix(Fq, N, N1)
                if Q.rank() == N1:
                    P = Q
                    break
            if P is None:
                return None
            forms = [P.transpose() * Y * P for Y in forms]
            N = N1

    polys = [mat_to_quad(Y, N) for Y in forms]
    rels = len(polys)
    monos = list(_monomials_deg2(N))
    index = {e: i for i, e in enumerate(monos)}
    rows = []
    for p in polys:
        row = [Fq.zero()] * len(monos)
        for e, c in p.items():
            row[index[e]] += c
        rows.append(row)
    rank = matrix(Fq, rows).rank()
    return {"N": N, "ln": ln, "t": t, "s": s, "rels": rels, "rank": rank,
            "deficit": rels - rank, "deficit_expected": t * ell, "polys": polys}


def mat_to_vec(Mx):
    return vector(Mx.base_ring(),
                  [Mx[i, j] for i in range(Mx.nrows()) for j in range(Mx.ncols())])


def _monomials_deg2(N):
    for a in range(N):
        e = [0] * N
        e[a] = 2
        yield tuple(e)
        for b in range(a + 1, N):
            e = [0] * N
            e[a] = 1
            e[b] = 1
            yield tuple(e)


# ---------------------------------------------------------------
#  exact Hilbert function by Macaulay ranks
# ---------------------------------------------------------------
def monomials_exact(n, d):
    out = []
    if n == 1:
        return [(d,)]
    cur = []

    def rec(i, left):
        if i == n - 1:
            out.append(tuple(cur + [left]))
            return
        for e in range(left + 1):
            cur.append(e)
            rec(i + 1, left - e)
            cur.pop()

    rec(0, d)
    return out


def macaulay_hf(Fq, polys, N, dmax, max_entries=210000000):
    HF = [None] * (dmax + 1)
    ranks = [None] * (dmax + 1)
    HF[0] = 1
    ranks[0] = 0
    done = [0]
    if dmax >= 1:
        HF[1] = N
        ranks[1] = 0
        done.append(1)
    for d in range(2, dmax + 1):
        ncols = nmono(N, d)
        nmul = nmono(N, d - 2)
        nrows = len(polys) * nmul
        if nrows * ncols > max_entries:
            break
        cols = monomials_exact(N, d)
        index = {e: i for i, e in enumerate(cols)}
        rows = []
        for p in polys:
            items = list(p.items())
            for mu in monomials_exact(N, d - 2):
                row = [Fq.zero()] * ncols
                for e, c in items:
                    row[index[tuple(x + y for x, y in zip(e, mu))]] += c
                rows.append(row)
        r = matrix(Fq, rows).rank()
        ranks[d] = r
        HF[d] = ncols - r
        done.append(d)
    return HF, ranks, done


def cumsum(hf):
    """Cumulative sums; entries beyond the computed range (None) add 0."""
    out = []
    s = 0
    for x in hf:
        s += x if x is not None else 0
        out.append(s)
    return out


# ---------------------------------------------------------------
#  main
# ---------------------------------------------------------------
CASES = [
    # (v, o, ell, q, seed), q = 16 fixed, and every (v,o) satisfies
    # 2o < v < 3o, so s = 3 = t: the s*lo-lv-1 linear constraints are imposed
    # and the guessing exponent is zero.
    # With l = 2 the reduced system has N = 6v-2o+1 variables and the d = 3
    # Macaulay matrix has (t^2 m)*N rows and C(N+2,3) columns.  Inside
    # 2o < v < 3o this leaves exactly the five points below within the budget;
    # the next one, (11,4) N=59, needs 3.1e8 entries (~2.5 GB) and is left out.
    #   (v,o)  N   rels   M   D_HF   d=3 entries
    (5, 2, 2, 16, 11),      #  27    72   66    5    7.1e6
    (7, 3, 2, 16, 12),      #  37   108  102    6    3.7e7
    (8, 3, 2, 16, 13),      #  43   108  102    7    6.6e7
    (9, 4, 2, 16, 14),      #  47   144  138    6    1.3e8
    (10, 4, 2, 16, 15),     #  53   144  138    7    2.0e8
]


# ---------------------------------------------------------------
#  UOV instances (symmetric forms, m = o)
# ---------------------------------------------------------------
def build_uov_reduced(Fq, v, o, t, seed=None):
    """Reduced system of the t-block attack on a UOV instance over F_q.

    P_k(y_i) for 1 <= i <= t and P'_k(y_i,y_j) for i < j (symmetric polar
    form), i.e. t(t+1)/2 * m relations with m = o and a rank deficit of t.
    At t = s the s*o-v-1 linear constraints are imposed as a generic section.
    """
    if seed is not None:
        set_random_seed(seed)
    n = v + o
    sym = (Fq.characteristic() != 2)
    Q = []
    for _ in range(o):
        F = matrix(Fq, n, n)
        for i in range(n):
            for j in range(i, n):
                F[i, j] = Fq.random_element()
        for i in range(v, n):
            for j in range(i, n):
                F[i, j] = Fq.zero()
        if sym:
            for i in range(n):
                for j in range(i):
                    F[i, j] = F[j, i]
        Q.append(F)
    T = identity_matrix(Fq, n)
    for i in range(v):
        for j in range(o):
            T[i, v + j] = Fq.random_element()
    Q = [T.transpose() * F * T for F in Q]
    B = [Q[k] + Q[k].transpose() for k in range(o)]

    Ws = []
    for _ in range(t):
        W = None
        for _ in range(500):
            Wc = zero_matrix(Fq, n, n)
            for Bk in B:
                c = Fq.random_element()
                if c != 0:
                    Wc += c * Bk
            if Wc.rank() == n:
                W = Wc
                break
        if W is None:
            return None
        Ws.append(W)

    N = (t - 1) * n
    Nm = []
    for i in range(t - 1):
        Mi = zero_matrix(Fq, n, N)
        for r in range(n):
            Mi[r, i * n + r] = Fq.one()
        Nm.append(Mi)
    Mt = zero_matrix(Fq, n, N)
    Wti = Ws[t - 1].inverse()
    for i in range(t - 1):
        Mt[:, i * n:(i + 1) * n] = Wti * Ws[i]
    Nm.append(Mt)

    forms = []
    for i in range(t):
        Ni = Nm[i]
        for k in range(o):
            forms.append(Ni.transpose() * Q[k] * Ni)
    for i in range(t):
        for j in range(i + 1, t):
            for k in range(o):
                forms.append(Nm[i].transpose() * B[k] * Nm[j])

    s = bound_s(v, o)
    if t == s:
        N1 = (s - 1) * n - (s * o - v - 1)
        if N1 < N:
            P = None
            for _ in range(100):
                Qr = random_matrix(Fq, N, N1)
                if Qr.rank() == N1:
                    P = Qr
                    break
            if P is None:
                return None
            forms = [P.transpose() * Y * P for Y in forms]
            N = N1

    polys = [mat_to_quad(Y, N) for Y in forms]
    rels = len(polys)
    monos = list(_monomials_deg2(N))
    index = {e: i for i, e in enumerate(monos)}
    rows = []
    for p in polys:
        row = [Fq.zero()] * len(monos)
        for e, c in p.items():
            row[index[e]] += c
        rows.append(row)
    rank = matrix(Fq, rows).rank()
    return {"N": N, "t": t, "s": s, "rels": rels, "rank": rank,
            "deficit": rels - rank, "deficit_expected": t, "polys": polys}


UOV_CASES = [
    # (v, o, t, q, seed).  m = o public forms, n = v+o must be even for q even
    # (the polar matrices are alternating, so W has even rank).  t = 3 needs
    # v >= 2o, t = 4 needs v >= 3o.
    #   (v,o)  t   q      N   rels   M   d=3 entries
    (4, 2, 3, 16, 51),      #  11    12    9    3.8e4
    (6, 2, 3, 16, 52),      #  16    12    9    1.6e5
    (8, 2, 3, 256, 53),     #  20    12    9    3.7e5
    (10, 4, 3, 256, 54),    #  27    24   21    2.4e6
    (6, 2, 4, 16, 55),      #  23    20   16    1.1e6
    (8, 2, 4, 256, 56),     #  30    20   16    3.0e6
    (9, 3, 4, 16, 57),      #  34    30   26    7.3e6
    (12, 4, 4, 256, 58),    #  45    40   36    2.9e7
    # t = 2 (classical attack, v < 2o): here M > N, so D exists -- contrast
    # with the t = 3,4 rows above, where m = o forces M < N.
    (10, 8, 2, 16, 61),     #  13    24   22    1.4e5
    (12, 8, 2, 256, 62),    #  17    24   22    4.0e5
]


def report_body(Fq, info, ts):
    """Print the prediction/measurement table of one instance; return a row."""
    N, rels, M = info["N"], info["rels"], info["rank"]
    D = degree_of_regularity(M, N)
    Dhf = degree_of_regularity_hf(M, N)
    print("    N = %d, rels = %d, rank M = %d (deficit %d, expected %d)"
          % (N, rels, M, info["deficit"], info["deficit_expected"]))
    if D is None:
        print("    prediction: M = %d <= N = %d -> no D at k'=0" % (M, N))
    else:
        print("    prediction: M = %d > N = %d; D_FXL = %d, D_HF = %s"
              % (M, N, D, "%d" % Dhf if Dhf is not None else "none"))
    print("    predicted p_0..p_8: %s"
          % " ".join("%d" % hilbert_coeff(M, N, d) for d in range(9)))
    if info["deficit"] != info["deficit_expected"]:
        print("    NOTE: deficit %d != expected %d"
              % (info["deficit"], info["deficit_expected"]))
    dmax = min(8, (D + 2) if D is not None else 8)
    t2 = time.time()
    HF, ranks, done = macaulay_hf(Fq, info["polys"], N, dmax)
    h = cumsum(HF)
    dtop = max(done)
    if D is not None:
        dtop = max(dtop, D)
    cum, hf_pred = predicted_series(M, N, dtop)
    if Dhf is not None:                 # HF(d) = 0, h(d) = h(D_HF-1) beyond D_HF
        L = cum[Dhf - 1] if Dhf >= 1 else 0
        for d in range(Dhf, len(cum)):
            hf_pred[d] = 0
            cum[d] = L
    print("    Macaulay ranks for d = %s  (%.1f s)"
          % (",".join(str(d) for d in done), time.time() - t2))
    print("      %2s %10s %10s %10s %10s %6s"
          % ("d", "HF_meas", "HF_pred", "h_meas", "p_pred", "h-p"))
    for d in done:
        print("      %2d %10d %10d %10d %10d %6d"
              % (d, HF[d], hf_pred[d], h[d], cum[d], h[d] - cum[d]))
    first = None
    for d in done:
        if h[d] != cum[d]:
            first = d
            break
    dm = max(done)
    gap = h[dm] - cum[dm]
    if first is None:
        print("    -> matches the semi-regular prediction in every computed degree")
    else:
        print("    -> first difference at d = %d (h-p = %d)" % (first, gap))
    print()
    return (N, M, Dhf, dm, gap, first, ts)


def main():
    t0 = time.time()
    bar = "=" * 96
    print(bar)
    print("  Hilbert series of the reduced systems: SNOVA (F_q) and UOV")
    print("  semi-regular prediction vs exact Macaulay ranks")
    print(bar)
    print("""
  Prediction.  For a reduced system with N variables, rels relations and rank
  M = rels - deficit, the semi-regular model gives
      HF(d) = [z^d] (1-z^2)^M/(1-z)^N ,  p_d = [z^d] (1-z^2)^M/(1-z)^(N+1)
      D_HF  = min { d : HF(d) <= 0 } ,   D_FXL = min { d : p_d <= 0 }
  (both exist only when M > N).  The comparison truncates at D_HF.
  Measurement.  HF(d) = #(monomials of degree d) - rank(degree-d Macaulay
  matrix) over F_q.  At t = s the s*o-v-1 linear constraints are imposed as
  a generic linear section (SNOVA: s*lo-lv-1).
""")
    results = []

    # ---- UOV over F_q (symmetric forms, m = o) -- cheap, runs first ----
    for (v, o, t, q, seed) in UOV_CASES:
        Fq = GF(q)
        t1 = time.time()
        info = build_uov_reduced(Fq, v, o, t, seed)
        if info is None:
            print("  UOV (%d,%d,t=%d,q=%d): no invertible W" % (v, o, t, q))
            continue
        print("-" * 96)
        print("  UOV (v=%d, o=%d, t=%d, q=%d):  n=%d, N=%d, rels=%d"
              % (v, o, t, q, v + o, info["N"], info["rels"]))
        if info["t"] == info["s"]:
            nc = info["s"] * o - v - 1
            print("    (t = s = %d: %d = s*o-v-1 linear constraints imposed)"
                  % (info["s"], nc))
        print("    build+rank: %.1f s" % (time.time() - t1))
        results.append(("U(%d,%d,t=%d,q=%d)" % (v, o, t, q),) +
                       report_body(Fq, info, info["t"] == info["s"]))

    # ---- SNOVA over F_q (t = l+1) ----
    for (v, o, ell, q, seed) in CASES:
        Fq = GF(q)
        t1 = time.time()
        info = build_snova(Fq, v, o, ell, seed)
        if info is None:
            print("  SNOVA (%d,%d,l=%d,q=%d): no invertible W" % (v, o, ell, q))
            continue
        print("-" * 96)
        print("  SNOVA (v=%d, o=%d, l=%d, q=%d):  n=%d, ln=%d, t=%d, N=%d, rels=%d"
              % (v, o, ell, q, v + o, ell * (v + o), info["t"], info["N"],
                 info["rels"]))
        if info["t"] == info["s"]:
            nc = info["s"] * ell * o - ell * v - 1
            print("    (t = s = %d: %d = s*lo-lv-1 linear constraints imposed)"
                  % (info["s"], nc))
        print("    build+rank: %.1f s" % (time.time() - t1))
        results.append(("S(%d,%d,l=%d,q=%d)" % (v, o, ell, q),) +
                       report_body(Fq, info, info["t"] == info["s"]))

    # ---- summary ----
    print(bar)
    print("  SUMMARY: measured minus predicted at the deepest computed degree")
    print("  %-18s %4s %6s %5s %4s %4s %5s %8s %6s  %s"
          % ("instance", "N", "M", "M/N", "t=s", "D_HF", "d_max", "h-p",
             "first", "verdict"))
    for (tag, N, M, Dhf, dm, gap, first, ts) in results:
        if first is None:
            verdict = "match"
        elif first == 3:
            verdict = "extra linear syzygies"
        else:
            verdict = "differs at d=%d" % first
        print("  %-18s %4d %6d %5.2f %4s %4s %5d %8d %6s  %s"
              % (tag, N, M, float(M) / N, "yes" if ts else "-",
                 Dhf if Dhf is not None else "-", dm, gap,
                 first if first is not None else "-", verdict))
    print(bar)
    print("  total %.1f s" % (time.time() - t0))
    print(bar)


main()

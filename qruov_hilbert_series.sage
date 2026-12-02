# ============================================================
#  qruov_hilbert_series.sage
#
#  QR-UOV in the lifted representation: small instances over F_{q^l}
#  with a small prime q >= 3, prediction vs measurement of the Hilbert
#  series of the reduced system.
#
#  --------------------------------------------------------------------
#  1. The lifted representation
#  --------------------------------------------------------------------
#  QR-UOV with parameters (q, v, m, l) is the UOV instance over F_{q^l}
#  with
#      V = v/l vinegar,  O = m/l oil,  m public forms,
#  n = V + O variables over F_{q^l} (the paper's substitution
#  (v,o,q,m) <- (v/l, m/l, q^l, m)).  Over F_{q^l} the quotient-ring
#  structure of the public matrices is invisible: it is an ordinary UOV
#  map with O = m/l oil variables and m = l*O forms.
#
#  --------------------------------------------------------------------
#  2. The reduced system
#  --------------------------------------------------------------------
#  With t blocks and the relation W_t y_t = W_1 y_1 + ... + W_{t-1} y_{t-1}
#  (W_i invertible in span{B_k}, B_k = Q_k + Q_k^T; q is odd, so the polar
#  matrices are symmetric and n need not be even), the attack writes
#  t(t+1)m/2 homogeneous quadrics in N = (t-1)n variables of rank
#      M = t(t+1)m/2 - t .
#  At t = s = min{t : t*O > V} it also imposes the s*O - V - 1 linear
#  constraints of Table 1 (generic section, N = (s-1)n - (s*O-V-1)); every
#  case below has (t-1)O < V < tO, i.e. t = s, so the section is always
#  applied.  The semi-regular model gives
#      HF(d) = [z^d] (1-z^2)^M/(1-z)^N ,  p_d = [z^d] (1-z^2)^M/(1-z)^(N+1)
#      D_HF  = min { d : HF(d) <= 0 } ,   D_FXL = min { d : p_d <= 0 }
#  and the measurement is
#      HF(d) = #(monomials of degree d) - rank(degree-d Macaulay matrix).
#
#  --------------------------------------------------------------------
#  3. Cost
#  --------------------------------------------------------------------
#  q >= 3 means F_{q^l} is an odd-characteristic extension field, for
#  which Sage has no fast matrix class (unlike F_{2^e}); the rank is a
#  generic elimination.  The largest case here is N = 27 (1080 x 3654 at
#  d = 3, well under a minute); for larger N the degree budget
#  max_entries stops d = 4 early.  d = 3 is the first degree that can
#  differ from the prediction, and the gap there is the number of linear
#  syzygies.
#
#  Usage:  sage qruov_hilbert_series.sage
# ============================================================

from sage.all import *
import time
import math

# ---------------------------------------------------------------
#  prediction (pure arithmetic)
# ---------------------------------------------------------------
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


def bound_s(V, O):
    return V // O + 1 if V % O == 0 else (V + O - 1) // O


def shapes(V, O, m, t):
    """(N, rels, M) of the reduced system at t blocks."""
    n = V + O
    s = bound_s(V, O)
    N = (s - 1) * n - (s * O - V - 1) if t >= s else (t - 1) * n
    rels = t * (t + 1) // 2 * m
    return N, rels, rels - t


# ---------------------------------------------------------------
#  the reduced system
# ---------------------------------------------------------------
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


def mat_to_quad(Y, N):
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


def build_lifted(Fq, V, O, Mforms, t, seed=None):
    """Reduced system at t = s blocks of the lifted instance over F_{q^l}.

    V vinegar and O oil variables, Mforms = l*O public forms.  Returns None
    if no invertible W in span{B_k} was found.
    """
    if seed is not None:
        set_random_seed(seed)
    n = V + O
    sym = (Fq.characteristic() != 2)
    Q = []
    for _ in range(Mforms):
        F = matrix(Fq, n, n)
        for i in range(n):
            for j in range(i, n):
                F[i, j] = Fq.random_element()
        for i in range(V, n):
            for j in range(i, n):
                F[i, j] = Fq.zero()
        if sym:
            for i in range(n):
                for j in range(i):
                    F[i, j] = F[j, i]
        Q.append(F)
    T = identity_matrix(Fq, n)
    for i in range(V):
        for j in range(O):
            T[i, V + j] = Fq.random_element()
    Q = [T.transpose() * F * T for F in Q]
    B = [Q[k] + Q[k].transpose() for k in range(Mforms)]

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
        for k in range(Mforms):
            forms.append(Ni.transpose() * Q[k] * Ni)
    for i in range(t):
        for j in range(i + 1, t):
            for k in range(Mforms):
                forms.append(Nm[i].transpose() * B[k] * Nm[j])

    s = bound_s(V, O)
    if t >= s:
        N1 = (s - 1) * n - (s * O - V - 1)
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


def macaulay_hf(Fq, polys, N, dmax, max_entries=50000000):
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
    out = []
    s = 0
    for x in hf:
        s += x if x is not None else 0
        out.append(s)
    return out


# ---------------------------------------------------------------
#  cases:  q small prime >= 3,  (t-1)O < V < tO  (so t = s),  t >= 3
# ---------------------------------------------------------------
CASES = [
    # (q, l, V, O, t, seed)
    #  q   l   GF     V   O  t    N   rels   M   M/N   D_HF   d=3 entries
    (3, 2, 5, 2, 3, 71),    #  9     5   2  3   14    24   21  1.50    5    1.9e5
    (3, 3, 5, 2, 3, 72),    # 27     5   2  3   14    36   33  2.36    4    2.8e5
    (3, 4, 5, 2, 3, 73),    # 81     5   2  3   14    48   45  3.21    3    3.8e5
    (5, 2, 5, 2, 3, 74),    # 25     5   2  3   14    24   21  1.50    5    1.9e5
    (7, 2, 5, 2, 3, 75),    # 49     5   2  3   14    24   21  1.50    5    1.9e5
    (3, 2, 7, 3, 3, 76),    #  9     7   3  3   19    36   33  1.74    5    9.1e5
    (5, 2, 7, 3, 3, 77),    # 25     7   3  3   19    36   33  1.74    5    9.1e5
    (3, 2, 8, 3, 3, 78),    #  9     8   3  3   22    36   33  1.50    7    1.6e6
    (3, 2, 7, 2, 4, 79),    #  9     7   2  4   27    40   36  1.33    9    3.9e6
]


def main():
    t0 = time.time()
    bar = "=" * 96
    print(bar)
    print("  QR-UOV, lifted representation over F_{q^l} (q small prime >= 3)")
    print("  reduced system of the extended attack, (t-1)O < V < tO (t = s)")
    print("  semi-regular Hilbert series: prediction vs exact Macaulay ranks")
    print(bar)
    print("""
  Prediction.  N variables, M = rels - t independent quadrics:
      HF(d) = [z^d] (1-z^2)^M/(1-z)^N ,  p_d = [z^d] (1-z^2)^M/(1-z)^(N+1)
      D_HF = min { d : HF(d) <= 0 } ,   D_FXL = min { d : p_d <= 0 }
  Measurement.  HF(d) = #(monomials of degree d) - rank(degree-d Macaulay
  matrix); d = 0,1,2 are forced and d = 3 is the first degree that can
  differ (the gap there is the number of linear syzygies).
""")
    print("  %-3s %2s %5s %2s %2s %2s %4s %5s %5s %6s %5s %5s  %s"
          % ("q", "l", "GF", "V", "O", "t", "N", "rels", "M", "M/N", "D_HF",
             "d_max", "verdict"))
    for (q, ell, V, O, t, seed) in CASES:
        Fq = GF(q ** ell)
        N, rels, M = shapes(V, O, ell * O, t)
        Dhf = degree_of_regularity_hf(M, N)
        D = degree_of_regularity(M, N)
        t1 = time.time()
        info = build_lifted(Fq, V, O, ell * O, t, seed)
        if info is None:
            print("  q=%d l=%d V=%d O=%d t=%d: no invertible W -- skipped"
                  % (q, ell, V, O, t))
            continue
        if info["N"] != N or info["rels"] != rels:
            print("    NOTE: built %d vars / %d rels, expected %d / %d"
                  % (info["N"], info["rels"], N, rels))
        if info["deficit"] != info["deficit_expected"]:
            print("    NOTE: deficit %d != t = %d"
                  % (info["deficit"], info["deficit_expected"]))
        HF, ranks, done = macaulay_hf(Fq, info["polys"], info["N"],
                                      min(8, (D + 2) if D is not None else 8))
        h = cumsum(HF)
        dtop = max(done)
        if D is not None:
            dtop = max(dtop, D)
        cum, hf_pred = predicted_series(M, info["N"], dtop)
        if Dhf is not None:
            L = cum[Dhf - 1] if Dhf >= 1 else 0
            for d in range(Dhf, len(cum)):
                hf_pred[d] = 0
                cum[d] = L
        first = None
        for d in done:
            if h[d] != cum[d]:
                first = d
                break
        verdict = "match" if first is None else "differs at d=%d" % first
        print("  %-3d %2d %5d %2d %2d %2d %4d %5d %5d %6.2f %5s %5d  %s  (%.0f s)"
              % (q, ell, q ** ell, V, O, t, N, rels, M, float(M) / N,
                 Dhf if Dhf is not None else "-", max(done), verdict,
                 time.time() - t1))
        print("      d    HF_meas    HF_pred     h_meas     p_pred    h-p")
        for d in done:
            print("      %2d %10d %10d %10d %10d %6d"
                  % (d, HF[d], hf_pred[d], h[d], cum[d], h[d] - cum[d]))
        print()
    print(bar)
    print("  total %.1f s" % (time.time() - t0))
    print(bar)


main()

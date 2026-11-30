"""
Independent Python verifier for FORM-20970 (Positive Implicational Logic, length-15 candidates
and complete resolution of Ulrich's open candidate u4 = CCCpqrCCrCrsCqs).
"""
import time

def to_polish(f):
    if isinstance(f, int):
        return "pqrstuvwxyzabcdefghijklmno"[f % 26]
    return "C" + to_polish(f[0]) + to_polish(f[1])

def length_of(f):
    if isinstance(f, int):
        return 1
    return 1 + length_of(f[0]) + length_of(f[1])

def vars_of(f, res=None):
    if res is None:
        res = set()
    if isinstance(f, int):
        res.add(f)
    else:
        vars_of(f[0], res)
        vars_of(f[1], res)
    return res

def shift_vars(f, offset):
    if isinstance(f, int):
        return f + offset
    return (shift_vars(f[0], offset), shift_vars(f[1], offset))

def occurs(v, t):
    if isinstance(t, int):
        return v == t
    return occurs(v, t[0]) or occurs(v, t[1])

def apply_sub(t, sub):
    if isinstance(t, int):
        while isinstance(t, int) and t in sub:
            t = sub[t]
        if isinstance(t, tuple):
            return (apply_sub(t[0], sub), apply_sub(t[1], sub))
        return t
    return (apply_sub(t[0], sub), apply_sub(t[1], sub))

def unify(t1, t2):
    sub = {}
    stack = [(t1, t2)]
    while stack:
        a, b = stack.pop()
        while isinstance(a, int) and a in sub:
            a = sub[a]
        while isinstance(b, int) and b in sub:
            b = sub[b]
        if a == b:
            continue
        if isinstance(a, int):
            b_app = apply_sub(b, sub)
            if occurs(a, b_app):
                return None
            sub[a] = b_app
        elif isinstance(b, int):
            a_app = apply_sub(a, sub)
            if occurs(b, a_app):
                return None
            sub[b] = a_app
        else:
            stack.append((a[0], b[0]))
            stack.append((a[1], b[1]))
    return sub

def canon(f):
    mapping = {}
    def go(t):
        if isinstance(t, int):
            if t not in mapping:
                mapping[t] = len(mapping)
            return mapping[t]
        return (go(t[0]), go(t[1]))
    return go(f)

def condense(major, minor):
    if not isinstance(major, tuple):
        return None
    offset = (max(vars_of(major)) + 1) if vars_of(major) else 0
    minor_s = shift_vars(minor, offset)
    sub = unify(major[0], minor_s)
    if sub is None:
        return None
    return canon(apply_sub(major[1], sub))

# Dyckhoff's LJT contraction-free sequent calculus for PIL
def ljt_valid(gamma, goal, memo=None):
    if memo is None:
        memo = {}
    while isinstance(goal, tuple):
        gamma = gamma | {goal[0]}
        goal = goal[1]
    if goal in gamma:
        return True
    changed = True
    while changed:
        changed = False
        new_gamma = set(gamma)
        for f in gamma:
            if isinstance(f, tuple) and isinstance(f[0], int) and f[0] in gamma:
                new_gamma.remove(f)
                new_gamma.add(f[1])
                changed = True
        gamma = frozenset(new_gamma)
        if goal in gamma:
            return True
    state = (gamma, goal)
    if state in memo:
        return memo[state]
    for f in gamma:
        if isinstance(f, tuple) and isinstance(f[0], tuple):
            C, D = f[0]
            B = f[1]
            rest = gamma - {f}
            if ljt_valid(rest | {(D, B)}, (C, D), memo) and ljt_valid(rest | {B}, goal, memo):
                memo[state] = True
                return True
    memo[state] = False
    return False

def chain(base, vs):
    t = base
    for v in vs:
        t = (t, v)
    return t

def u4Seq(n):
    if n == 0:
        return (((0, 1), 2), ((2, (2, 3)), (1, 3)))
    m = n - 1
    if m % 2 == 0:
        k = m // 2
        B = ((0, (0, 1)), (2, 1))
        A = chain(B, list(range(3, 3 + 2 * k)))
        C = chain(0, list(range(3, 3 + 2 * k + 1)))
        return ((A, (A, 3 + 2 * k)), C)
    else:
        k = m // 2
        A = chain(0, list(range(1, 1 + 2 * k + 1)))
        B = ((0, (0, 2 * k + 3)), (2 * k + 4, 2 * k + 3))
        C = chain(B, list(range(1, 1 + 2 * k + 2)))
        return ((A, (A, 2 * k + 2)), C)

def f71Seq(n):
    if n == 0:
        return (((0, 1), 2), ((1, (2, 3)), (1, 3)))
    if n % 2 == 1:
        k = (n - 1) // 2
        L = chain(0, list(range(1, 2 * k + 1)))
        vs, vt, vu = 2 * k + 1, 2 * k + 2, 2 * k + 3
        B = ((vs, (0, vt)), (vs, vt))
        M = chain(B, list(range(1, 2 * k + 1)) + [vu])
        return ((L, M), (L, vu))
    else:
        k = (n - 2) // 2
        B = ((0, (1, 2)), (0, 2))
        mid = list(range(3, 3 + 2 * k + 1))
        vt = 3 + 2 * k + 1
        L = chain(B, mid)
        M = chain((1, 3), mid[1:] + [vt])
        return ((L, M), (L, vt))

def main():
    t0 = time.time()
    # 1. Verify all 4 candidates are PIL theorems
    u1 = ((0, 1), ((((2, 0), (1, 3)), (0, 3))))          # CCpqCCCrpCqsCps
    u2 = ((0, (1, 2)), (((3, 0), 1), (0, 2)))              # CCpCqrCCCspqCpr
    u3 = (((0, 1), 2), ((1, (2, 3)), (1, 3)))              # CCCpqrCCqCrsCqs
    u4 = (((0, 1), 2), ((2, (2, 3)), (1, 3)))              # CCCpqrCCrCrsCqs

    for name, f in [("u1", u1), ("u2", u2), ("u3", u3), ("u4", u4)]:
        assert length_of(f) == 15
        assert ljt_valid(frozenset(), f, {}), f"{name} failed LJT!"
        print(f"[OK] {name} = {to_polish(f)} (len=15, PIL theorem verified)")

    # 2. Verify u4Seq matches condensed detachment for n = 0..30
    seq_u4 = [u4]
    for n in range(1, 31):
        nxt = condense(u4, seq_u4[-1])
        assert nxt is not None
        assert nxt == canon(u4Seq(n)), f"u4Seq mismatch at n={n}"
        seq_u4.append(nxt)
    for n in range(31):
        expected_size = 15 if n == 0 else (12 * (n // 2) + 25 if n % 2 == 1 else 12 * (n // 2 - 1) + 23)
        assert length_of(seq_u4[n]) == expected_size, f"n={n}: got {length_of(seq_u4[n])}, exp {expected_size}"
        assert length_of(seq_u4[n]) >= 15
    print("[OK] u4Seq(n) matches D(u4, u4Seq(n-1)) and exact length formula for n=0..30")

    # 3. Verify no D(u4Seq(i), u4Seq(j)) succeeds for 1 <= i <= 30, 0 <= j <= 30
    for i in range(1, 31):
        for j in range(31):
            assert condense(seq_u4[i], seq_u4[j]) is None, f"Unexpected D(F{i}, F{j})!"
    # Also verify same-substitution obstruction u4Ant(i) vs u4ConL(i)
    for i in range(31):
        fi = u4Seq(i)
        assert unify(fi[0], fi[1][0]) is None
    print("[OK] No D(u4_i, u4_j) unifies for 1<=i<=30, 0<=j<=30; same-subst obstruction verified")

    # 4. Verify f71Seq (u3) for n = 0..30
    seq_u3 = [u3]
    for n in range(1, 31):
        nxt = condense(u3, seq_u3[-1])
        assert nxt is not None
        assert nxt == canon(f71Seq(n)), f"f71Seq mismatch at n={n}"
        seq_u3.append(nxt)
    for i in range(1, 31):
        for j in range(31):
            assert condense(seq_u3[i], seq_u3[j]) is None
    print("[OK] f71Seq(n) (u3 = CCCpqrCCqCrsCqs) verified for n=0..30 (min len = 15)")

    print(f"\nALL VERIFICATION CHECKS PASSED in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()

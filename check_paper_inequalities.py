#!/usr/bin/env python3
"""Independent pure-stdlib numerical audit of key inequalities in arXiv:2612.21789v1."""
import math
import random
from itertools import product

SQRT3 = math.sqrt(3.0)
B_CONST = 2.0 / SQRT3

def H_sq(x: float) -> float:
    return 15.0 * min(x - 1.0, 1.0)

def g_fn(t_deg: float) -> float:
    return 115.0 + t_deg - 100.0 * B_CONST * math.cos(math.radians(t_deg))

def g_plus(t_deg: float) -> float:
    return max(0.0, g_fn(t_deg))

def p_fn(x: float, theta_deg: float) -> float:
    if theta_deg > 90.0:
        return -g_plus(theta_deg - 90.0)
    if x <= 2.0:
        return 0.0
    v = min(1.0, x - 2.0)
    ang = math.degrees(math.asin(0.5 * v))
    return g_plus(min(90.0 - theta_deg, ang))

def tri_angles_area_R(x, y, z):
    """Given squared side lengths x, y, z, return (alpha, beta, gamma [deg], B, R^2) or None."""
    area16 = 4.0 * y * z - (y + z - x) ** 2
    if area16 <= 1e-15:
        return None
    C = math.sqrt(area16)
    B = C / SQRT3
    R2 = (x * y * z) / area16
    def ang(opp, s1, s2):
        cs = max(-1.0, min(1.0, (s1 + s2 - opp) / (2.0 * math.sqrt(s1 * s2))))
        return math.degrees(math.acos(cs))
    return ang(x, y, z), ang(y, x, z), ang(z, x, y), B, R2

def check_lemma_3_2(n_samples=200000):
    print("=== Checking Lemma 3.2 (local angle estimate) ===")
    # Check exact equality example from Appendix E: (33, 33, 114), sides 1, 1, 2 sin(57 deg)
    z_eq = (2.0 * math.sin(math.radians(57.0))) ** 2
    a, b, c, B, R2 = tri_angles_area_R(1.0, 1.0, z_eq)
    q = (-4.0, 2.0, 2.0)
    Q = (q[0]*a + q[1]*b + q[2]*c) / 3.0
    L = Q + sum((1.0 - max(0.0, qi)) * H_sq(xi) for qi, xi in zip(q, (1.0, 1.0, z_eq)))
    ps = p_fn(1.0, a) + p_fn(1.0, b) + p_fn(z_eq, c)
    print(f"  Equality witness (33,33,114): R={math.sqrt(R2):.6f}, Q={Q:.6f}, L={L:.6f}, "
          f"p_sum={ps:.6f}, 100(B-1)={100*(B-1):.6f}, margin={100*(B-1)-(L+ps):.6e}")

    # Extreme q vertices: (0,0,0), permutations of (2,0,-2), permutations of (2,2,-4)
    q_verts = [
        (0,0,0),
        (2,0,-2), (2,-2,0), (0,2,-2), (0,-2,2), (-2,2,0), (-2,0,2),
        (2,2,-4), (2,-4,2), (-4,2,2),
    ]
    rng = random.Random(42)
    min_margin = float("inf")
    worst = None
    tested = 0
    for _ in range(n_samples):
        # Sample triangle via circumradius R in (0.577, 1.0) and angles
        R = rng.uniform(1.0 / SQRT3, 1.0 - 1e-9)
        if rng.random() < 0.25:
            R = 1.0 - 10 ** (-rng.uniform(2, 9))
        # Need each side >= 1 => sin(ang) >= 1/(2R)
        smin = 1.0 / (2.0 * R)
        if smin >= SQRT3 / 2.0:
            continue
        amin = math.asin(smin)
        amax = math.pi - 2.0 * amin
        if amin >= amax:
            continue
        # Sample two angles >= amin summing <= pi - amin
        mode = rng.random()
        if mode < 0.15:
            # Near (amin, amin, pi-2amin)
            t1 = amin + rng.random() * 0.05
            t2 = amin + rng.random() * 0.05
        elif mode < 0.3:
            # Near right triangle
            t1 = rng.uniform(amin, math.pi/2 - amin)
            t2 = math.pi/2 + rng.uniform(-0.02, 0.02)
        elif mode < 0.45:
            # Near side^2 = 2
            t1 = math.asin(min(0.9999, math.sqrt(2.0)/(2*R))) + rng.uniform(-0.02, 0.02)
            t1 = max(amin, min(math.pi - 2*amin, t1))
            t2 = rng.uniform(amin, math.pi - amin - t1)
        else:
            t1 = rng.uniform(amin, math.pi - 2*amin)
            t2 = rng.uniform(amin, math.pi - amin - t1)
        t3 = math.pi - t1 - t2
        if t3 < amin:
            continue
        angs = sorted([t1, t2, t3])
        xs = [(2*R*math.sin(t))**2 for t in angs]
        if xs[0] < 1.0 - 1e-9 or xs[2] >= 4.0:
            continue
        degs = [math.degrees(t) for t in angs]
        B = 2.0 * R * R * (math.sin(2*angs[0]) + math.sin(2*angs[1]) + math.sin(2*angs[2])) / SQRT3
        ps = sum(p_fn(xi, di) for xi, di in zip(xs, degs))
        hs = [H_sq(xi) for xi in xs]
        rhs = 100.0 * (B - 1.0)
        for q in q_verts:
            Q = (q[0]*degs[0] + q[1]*degs[1] + q[2]*degs[2]) / 3.0
            L = Q + sum((1.0 - max(0.0, qi)) * hi for qi, hi in zip(q, hs))
            margin = rhs - (L + ps)
            if margin < min_margin:
                min_margin = margin
                worst = (degs, xs, R, q, margin)
        tested += 1
    print(f"  Tested {tested} valid triangles x 10 q-vertices. Min margin = {min_margin:.6e}")
    print(f"  Worst: degs={[round(d,4) for d in worst[0]]}, R={worst[2]:.6f}, q={worst[3]}")

def check_lemma_9_1(n_samples=150000):
    print("=== Checking Lemma 9.1 (Delaunay quadrilateral estimate 9.2) ===")
    rng = random.Random(123)
    min_margin = float("inf")
    worst = None
    tested = 0
    for _ in range(n_samples):
        # Construct ABD and BCD sharing BD of length d in [1, 2)
        d = rng.uniform(1.0, 1.9999)
        if rng.random() < 0.2:
            d = rng.uniform(1.0, 1.15)
        # Circumradius R < 1 => d/(2R) > d/2 => sin(a) > d/2, sin(c) > d/2
        # Sample c in (asin(d/2), pi - asin(d/2)), and a in (asin(d/2), pi - c]
        smin = math.asin(d / 2.0)
        if 2 * smin >= math.pi:
            continue
        c = rng.uniform(smin + 1e-6, math.pi - smin - 1e-6)
        a_max = min(math.pi - c, math.pi - smin - 1e-6)
        if smin + 1e-6 >= a_max:
            continue
        a = rng.uniform(smin + 1e-6, a_max)
        # For ABD: angle BAD = a, opposite side d, circumradius R1 = d/(2 sin a) < 1
        # Choose angle phi = ABD in range so both other sides >= 1
        def sample_tri_with_base(d, ang_opp):
            R = d / (2.0 * math.sin(ang_opp))
            if R >= 1.0:
                return None
            min_base_ang = math.asin(1.0 / (2.0 * R))
            lo = min_base_ang
            hi = math.pi - ang_opp - min_base_ang
            if lo > hi:
                return None
            phi = rng.uniform(lo, hi)
            psi = math.pi - ang_opp - phi
            s1 = 2 * R * math.sin(psi)  # AB
            s2 = 2 * R * math.sin(phi)  # AD
            if s1 < 1.0 - 1e-12 or s2 < 1.0 - 1e-12:
                return None
            B = 2 * s1 * s2 * math.sin(ang_opp) / SQRT3
            return phi, psi, s1, s2, B
        t1 = sample_tri_with_base(d, a)
        t2 = sample_tri_with_base(d, c)
        if t1 is None or t2 is None:
            continue
        phi, psi, u, v, B1 = t1
        beta, gamma2, s_CD, s_BC, B2 = t2
        ad, cd = math.degrees(a), math.degrees(c)
        phid, betad, psid, g2d = math.degrees(phi), math.degrees(beta), math.degrees(psi), math.degrees(gamma2)
        t_par = (2.0 / 3.0) if min(ad, cd) > 60.0 else 0.0
        # p_AB is opposite psi in ABD; p_BC is opposite gamma2=CDB in BCD; p_CD is opposite beta=CBD in BCD
        pAB = p_fn(u*u, psid)
        pBC = p_fn(s_BC*s_BC, g2d)
        pCD = p_fn(s_CD*s_CD, betad)
        lhs = 100.0 * ((B1 - 1.0) + (B2 - 1.0))
        rhs = (5.0 / 3.0) * (cd - 60.0) + t_par * (phid + betad - 120.0) + pAB - H_sq(u*u) + pBC + pCD
        margin = lhs - rhs
        if margin < min_margin:
            min_margin = margin
            worst = (d, ad, cd, phid, betad, u, v, s_BC, s_CD, margin)
        tested += 1
    print(f"  Tested {tested} valid Delaunay quads. Min margin = {min_margin:.6e}")
    print(f"  Worst: d={worst[0]:.4f}, a={worst[1]:.2f}, c={worst[2]:.2f}, phi={worst[3]:.2f}, beta={worst[4]:.2f}, u={worst[5]:.4f}, v={worst[6]:.4f}")

def check_lemma_9_4(n_samples=150000):
    print("=== Checking Lemma 9.4 (central triangle estimate 9.10) ===")
    def f_fn(C):
        return (4.0/3.0)*(C - 60.0) - 100.0*(B_CONST*math.sin(math.radians(C)) - 1.0)
    rng = random.Random(777)
    min_margin = float("inf")
    worst = None
    tested = 0
    for _ in range(n_samples):
        R = rng.uniform(1.0 / SQRT3, 1.0 - 1e-9)
        smin = 1.0 / (2.0 * R)
        if smin >= SQRT3 / 2.0:
            continue
        amin = math.asin(smin)
        a1 = rng.uniform(amin, math.pi - 2*amin)
        a2 = rng.uniform(amin, math.pi - amin - a1)
        a3 = math.pi - a1 - a2
        if a3 < amin:
            continue
        angs = [a1, a2, a3]
        degs = [math.degrees(t) for t in angs]
        xs = [(2*R*math.sin(t))**2 for t in angs]
        Cstars = [min(120.0, 180.0 - d, 2.0*math.degrees(math.asin(min(1.0, math.sqrt(x)/2.0))))
                  for d, x in zip(degs, xs)]
        B_T = 2*R*R*sum(math.sin(2*t) for t in angs)/SQRT3
        lhs = sum(f_fn(cs) for cs in Cstars)
        rhs = 100.0*(B_T - 1.0) + 40.0
        margin = rhs - lhs
        if margin < min_margin:
            min_margin = margin
            worst = (degs, R, Cstars, margin)
        tested += 1
    print(f"  Tested {tested} central triangles. Min margin = {min_margin:.6e}")
    print(f"  Worst: degs={[round(d,3) for d in worst[0]]}, R={worst[1]:.6f}, C*={[round(c,2) for c in worst[2]]}")

def check_eq_9_8():
    print("=== Checking Eq. (9.8) (mixed pair concavity) ===")
    min_m = float("inf")
    for i in range(6001):
        c = 60.0 + 60.0 * i / 6000.0
        m = 110.0 * (2.0 * math.sin(math.radians(c/2.0)) - 1.0) - (4.0/3.0)*(c - 60.0)
        if m < min_m:
            min_m = m
    print(f"  Min margin of 110(2sin(c/2)-1) - 4/3(c-60) on [60,120]: {min_m:.6e}")
    # Also check eq (9.4) margin for 60 <= c <= 90: 200(b sin c - 1) - (c - 60)
    min_m2 = min(200.0*(B_CONST*math.sin(math.radians(60.0 + 30.0*i/3000.0)) - 1.0) - 30.0*i/3000.0 for i in range(3001))
    print(f"  Min margin of 200(b sin c - 1) - (c - 60) on [60,90]: {min_m2:.6e}")
    # Also check (2.5)/(9.1): H(l^2) + 45 min(1, (l^2-2)_+) <= 100(l-1) for l >= 1
    min_m3 = float("inf")
    for i in range(10001):
        l = 1.0 + 2.0 * i / 10000.0
        x = l*l
        lhs = H_sq(x) + 45.0 * min(1.0, max(0.0, x - 2.0))
        rhs = 100.0 * (l - 1.0)
        if rhs - lhs < min_m3:
            min_m3 = rhs - lhs
    print(f"  Min margin of 100(l-1) - (H(l^2)+45min(1,(l^2-2)_+)) on [1,3]: {min_m3:.6e}")
    # Check 45 min(1, (l^2-2)_+) <= 62 (l-1)
    min_m4 = min(62.0*(1.0 + 2.0*i/10000.0 - 1.0) - 45.0*min(1.0, max(0.0, (1.0 + 2.0*i/10000.0)**2 - 2.0)) for i in range(10001))
    print(f"  Min margin of 62(l-1) - 45min(1,(l^2-2)_+) on [1,3]: {min_m4:.6e}")
    # Check fan coefficient: 200(sqrt(3)-1) - 140 - 20(2-sqrt(3)) = 220sqrt(3)-380
    print(f"  Fan leftover coeff: 220*sqrt(3)-380 = {220*SQRT3-380:.6f} (paper says > 1)")
    # Check wall drop bound: 60*(12/5) <= 100 * 2*(sqrt(3)-1)
    print(f"  Wall drop margin: 200(sqrt(3)-1) - 144 = {200*(SQRT3-1)-144:.6f}")

def check_appendix_c_walks():
    print("=== Checking Appendix C closed lattice walks ===")
    # 6 unit vectors in (1, e^{i pi/3}) basis
    dirs = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
    # 7-step walks starting with (1,0)
    area_counts = {}
    def dfs(step, x, y, area):
        if step == 7:
            if x == 0 and y == 0:
                a = abs(area)
                area_counts[a] = area_counts.get(a, 0) + 1
            return
        # Prune: Manhattan-like hex norm <= remaining steps
        rem = 7 - step
        hex_d = max(abs(x), abs(y), abs(x + y))
        if hex_d > rem:
            return
        for dx, dy in dirs:
            dfs(step + 1, x + dx, y + dy, area + x*dy - y*dx)
    dfs(1, 1, 0, 0)
    for k in sorted(area_counts):
        print(f"  7-step |A|={k}: {area_counts[k]*6} (raw x 6)")

def check_lemma_9_1_tight_boundary():
    """Specifically probe near the sharpest boundaries of Lemma 9.1 and Lemma 3.2."""
    print("=== Probing Lemma 9.1 sharp boundaries ===")
    def eval_9_2(d, ad, cd, phid, betad):
        a, c, phi, beta = map(math.radians, (ad, cd, phid, betad))
        psi = math.pi - a - phi
        g2 = math.pi - c - beta
        if psi <= 0 or g2 <= 0:
            return None
        R1 = d / (2*math.sin(a))
        R2 = d / (2*math.sin(c))
        if R1 >= 1.0 or R2 >= 1.0:
            return None
        u = 2*R1*math.sin(psi)
        v = 2*R1*math.sin(phi)
        sBC = 2*R2*math.sin(g2)
        sCD = 2*R2*math.sin(beta)
        if min(u, v, sBC, sCD) < 1.0 - 1e-12:
            return None
        B1 = 2*u*v*math.sin(a)/SQRT3
        B2 = 2*sBC*sCD*math.sin(c)/SQRT3
        t_par = (2.0/3.0) if min(ad, cd) > 60.0 else 0.0
        pAB = p_fn(u*u, math.degrees(psi))
        pBC = p_fn(sBC*sBC, math.degrees(g2))
        pCD = p_fn(sCD*sCD, betad)
        lhs = 100.0 * ((B1 - 1.0) + (B2 - 1.0))
        rhs = (5.0/3.0)*(cd - 60.0) + t_par*(phid + betad - 120.0) + pAB - H_sq(u*u) + pBC + pCD
        return lhs - rhs

    # Probe exact corners: a = c/2, d = 2 sin(c/2), c in [60, 120]
    min_c = float("inf")
    at_c = None
    for ci in range(600, 1200):
        cd = ci / 10.0
        d = 2.0 * math.sin(math.radians(cd/2.0))
        ad = cd / 2.0 + 1e-5
        betad = (180.0 - cd) / 2.0
        for phid in (180.0 - ad - 1e-5 - math.degrees(math.asin(1.0/(2*(d/(2*math.sin(math.radians(ad))))))),
                     math.degrees(math.asin(1.0/(2*(d/(2*math.sin(math.radians(ad)))))))):
            # clamp inside valid range
            if phid <= 30 or phid >= 150 - ad:
                continue
            m = eval_9_2(d, ad, cd, phid, betad)
            if m is not None and m < min_c:
                min_c = m
                at_c = (cd, ad, phid, betad)
    print(f"  Corner a=c/2 min margin: {min_c:.6e} at {at_c}")
    # Also probe exact equality at c=60, a=60, d=1, phi=60, beta=60
    print(f"  Equilateral (d=1, a=c=60, phi=beta=60): margin={eval_9_2(1.0, 60.0, 60.0, 60.0, 60.0):.6e}")
    # Probe c=120-, a=60+, d=sqrt(3)-, phi=60, beta=30
    print(f"  Limit (c=119.99, a=60.005, d=2sin(59.995), phi=60, beta=30.005): margin={eval_9_2(2*math.sin(math.radians(59.995)), 60.005, 119.99, 60.0, 30.005):.6e}")
    # Probe a=60-, t=0 vs a=60+, t=2/3 at c=80, d=2sin(40)
    d80 = 2*math.sin(math.radians(40))
    print(f"  c=80, a=59.999 (t=0): margin={eval_9_2(d80, 59.999, 80.0, 60.0, 50.0):.6e}")
    print(f"  c=80, a=60.001 (t=2/3): margin={eval_9_2(d80, 60.001, 80.0, 60.0, 50.0):.6e}")
    # Check eq (9.7) near a=60+, v=1.3
    for a_deg in [60.01, 65.0, 72.0]:
        u = 1.527
        v = 1.3
        # cot(psi) = (v/u - cos a)/sin a
        a = math.radians(a_deg)
        psi = math.degrees(math.atan2(math.sin(a), v/u - math.cos(a)))
        psi_d = math.degrees(math.asin(math.sin(math.radians(psi))/u))
        lhs_t = (2.0/3.0)*(psi - psi_d)
        print(f"  Eq 9.7 check a={a_deg}, u={u}, v={v}: psi={psi:.2f}, psi_d={psi_d:.2f}, t*(psi-psi_d)={lhs_t:.2f}")

def check_appendix_b_rim_weights():
    print("=== Checking Appendix B exterior rim weight tests (scale 6) ===")
    # Axial directions u_0..u_5
    u = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
    def add(p, q): return (p[0]+q[0], p[1]+q[1])
    def mul(k, p): return (k*p[0], k*p[1])
    rim_cases = [
        ("zigzag (5,3,0,5,3,0)", [10,6,0,10,6,0]),
        ("zigzag (5,3,0,5,5,0)", [10,6,0,10,10,0]),
        ("zigzag (5,5,0,5,3,0)", [10,10,0,10,6,0]),
        ("zigzag (5,5,0,5,5,0)", [10,10,0,10,10,0]),
        ("central (4,0,4,0,4,0)", [8,0,8,0,8,0]),
    ]
    tip_map = {
        (10,10): 10, (10,6): 8, (6,10): 8,
        (10,0): 2, (0,10): 2, (6,0): 4, (0,6): 4,
        (8,0): 4, (0,8): 4,
    }
    rad_map = {10: 6, 6: 6, 8: 6, 0: 4}
    for name, rw in rim_cases:
        # Build weights on [-5,5]^2 excluding origin
        w = {}
        for x in range(-5, 6):
            for y in range(-5, 6):
                if (x, y) != (0, 0):
                    w[(x, y)] = 3  # background = 3/2 * 2 = 3 at scale 6
        for i in range(6):
            w[u[i]] = rw[i]
            w[mul(2, u[i])] = rad_map[rw[i]]
            pair = (rw[i], rw[(i+1)%6])
            w[add(u[i], u[(i+1)%6])] = tip_map[pair]
        # Collect all equilateral faces in [-5,5]^2 not containing (0,0)
        faces = []
        for x in range(-5, 5):
            for y in range(-5, 5):
                f1 = ((x,y), (x+1,y), (x,y+1))
                f2 = ((x+1,y), (x+1,y+1), (x,y+1))
                for f in (f1, f2):
                    if (0,0) not in f:
                        faces.append(f)
        maxF = 0
        for f in faces:
            ws = [w[v] for v in f]
            val = sum(ws) - 3*min(ws)
            if val > maxF:
                maxF = val
        # Edge to opposite vertices map (only interior exterior edges, not rim edges)
        rim_edges = {frozenset((u[i], u[(i+1)%6])) for i in range(6)}
        edge_opps = {}
        for f in faces:
            for i in range(3):
                e = frozenset((f[i], f[(i+1)%3]))
                edge_opps.setdefault(e, []).append(f[(i+2)%3])
        maxE = 0
        for e, opps in edge_opps.items():
            if len(opps) == 2 and e not in rim_edges:
                a, b = tuple(e)
                val = w[a] + w[b] - w[opps[0]] - w[opps[1]]
                if val > maxE:
                    maxE = val
        # Wall drop test: at every vertex v with distance <= 3 from origin, check all pairs of neighbors 3 sectors apart
        maxH = 0
        for x in range(-4, 5):
            for y in range(-4, 5):
                if (x, y) == (0, 0):
                    continue
                v = (x, y)
                nbrs = [add(v, d) for d in u]
                for i in range(6):
                    n1, n2 = nbrs[i], nbrs[(i+3)%6]
                    if n1 == (0,0) or n2 == (0,0):
                        continue
                    # For rim vertices, only pairs delimiting 3 consecutive exterior sectors
                    if v in u:
                        idx = u.index(v)
                        # exterior neighbors in order: u[idx-1], tip_{idx-1}, 2u[idx], tip_idx, u[idx+1]
                        ext_n = [u[(idx-1)%6], add(u[idx], u[(idx-1)%6]), mul(2, u[idx]), add(u[idx], u[(idx+1)%6]), u[(idx+1)%6]]
                        if not ((n1, n2) in ((ext_n[0], ext_n[3]), (ext_n[1], ext_n[4]), (ext_n[3], ext_n[0]), (ext_n[4], ext_n[1]))):
                            continue
                    h = max(0, w[v] - w[n1]) + max(0, w[v] - w[n2])
                    if h > maxH:
                        maxH = h
        ok = (maxF <= 12 and maxE <= 6 and maxH * 5 <= 72)
        print(f"  {name:24s}: F={maxF:2d} (<=12), E={maxE:2d} (<=6), H={maxH:2d} (<=14.4)  [{'PASS' if ok else 'FAIL'}]")

if __name__ == "__main__":
    check_lemma_3_2()
    check_lemma_9_1()
    check_lemma_9_4()
    check_eq_9_8()
    check_lemma_9_1_tight_boundary()
    check_appendix_b_rim_weights()
    check_appendix_c_walks()

#!/usr/bin/env python3
import argparse, math, subprocess, sys
from fractions import Fraction

SPLIT = 134217729.0

def two_sum(a, b):
    s = a + b; v = s - a; return s, (a - (s - v)) + (b - v)

def quick_two_sum(a, b):
    s = a + b; return s, b - (s - a)

def two_prod(a, b):
    p = a * b
    ca = SPLIT * a; a_hi = ca - (ca - a); a_lo = a - a_hi
    cb = SPLIT * b; b_hi = cb - (cb - b); b_lo = b - b_hi
    return p, ((a_hi * b_hi - p) + a_hi * b_lo + a_lo * b_hi) + a_lo * b_lo

def dd(x, y=0.0):
    return x if isinstance(x, tuple) else quick_two_sum(float(x), float(y))

def dd_add(a, b):
    s1, s2 = two_sum(a[0], b[0]); t1, t2 = two_sum(a[1], b[1])
    s1, s2 = quick_two_sum(s1, s2 + t1)
    return quick_two_sum(s1, s2 + t2)

def dd_sub(a, b): return dd_add(a, (-b[0], -b[1]))

def dd_mul(a, b):
    p1, p2 = two_prod(a[0], b[0])
    return quick_two_sum(p1, p2 + a[0] * b[1] + a[1] * b[0])

def dd_div(a, b):
    q1 = a[0] / b[0]; r = dd_sub(a, dd_mul((q1, 0.0), b))
    q2 = r[0] / b[0]; r = dd_sub(r, dd_mul((q2, 0.0), b))
    return dd_add(quick_two_sum(q1, q2), (r[0] / b[0], 0.0))

def dd_sqrt(a):
    if a[0] <= 0.0: return (0.0, 0.0)
    x = 1.0 / math.sqrt(a[0]); ax = (a[0] * x, 0.0)
    s = dd_add(ax, dd_mul((0.5 * x, 0.0), dd_sub(a, dd_mul(ax, ax))))
    return dd_add(s, dd_div(dd_sub(a, dd_mul(s, s)), dd_mul((2.0, 0.0), s)))

def dd_abs(a): return (-a[0], -a[1]) if a[0] < 0.0 or (a[0] == 0.0 and a[1] < 0.0) else a
def dd_to_float(a): return a[0] + a[1]

def dd_atan_inv(n):
    x2 = dd_div((1.0, 0.0), (float(n * n), 0.0))
    term = dd_div((1.0, 0.0), (float(n), 0.0))
    tot, k = term, 1
    while abs(term[0]) > 1e-34:
        term = dd_mul(term, x2)
        d = dd_div(term, (float(2 * k + 1), 0.0))
        tot = dd_sub(tot, d) if k % 2 else dd_add(tot, d)
        k += 1
    return tot

DD_PI = dd_sub(dd_mul((16.0, 0.0), dd_atan_inv(5)), dd_mul((4.0, 0.0), dd_atan_inv(239)))
DD_HPI = dd_mul((0.5, 0.0), DD_PI)

def dd_sincos_small(y):
    y2 = dd_mul(y, y); s, c, st, ct = y, (1.0, 0.0), y, (1.0, 0.0)
    for k in range(1, 18):
        ct = dd_mul(ct, dd_div(dd_mul((-1.0, 0.0), y2), (float((2*k-1)*(2*k)), 0.0)))
        st = dd_mul(st, dd_div(dd_mul((-1.0, 0.0), y2), (float((2*k)*(2*k+1)), 0.0)))
        c, s = dd_add(c, ct), dd_add(s, st)
    return s, c

def dd_atan2(y, x):
    if y[0] == 0.0 and y[1] == 0.0: return (0.0, 0.0) if x[0] >= 0.0 else DD_PI
    if x[0] == 0.0 and x[1] == 0.0: return DD_HPI if y[0] > 0.0 else (-DD_HPI[0], -DD_HPI[1])
    ay, ax = dd_abs(y), dd_abs(x)
    t = dd_div(ay, ax) if ax[0] >= ay[0] else dd_div(ax, ay)
    z = (math.atan(t[0]), 0.0)
    for _ in range(3):
        s, c = dd_sincos_small(z)
        z = dd_add(z, dd_mul(dd_sub(dd_mul(t, c), s), c))
    ang = z if ax[0] >= ay[0] else dd_sub(DD_HPI, z)
    if x[0] < 0.0: ang = dd_sub(DD_PI, ang)
    return (-ang[0], -ang[1]) if y[0] < 0.0 else ang

def mat3_mul(A, B): return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def mat3_T(A): return [[A[j][i] for j in range(3)] for i in range(3)]
def mat3_vec(A, v): return [sum(A[i][j]*v[j] for j in range(3)) for i in range(3)]

def bareiss_det(M):
    n = len(M); A = [[int(M[i][j]) for j in range(n)] for i in range(n)]; sgn, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if sw is None: return 0
            A[k], A[sw] = A[sw], A[k]; sgn = -sgn
        p = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n): A[i][j] = (A[i][j]*p - A[i][k]*A[k][j]) // prev
            A[i][k] = 0
        prev = p
    return sgn * A[n - 1][n - 1]

def exp_so3(w):
    th = math.sqrt(sum(x*x for x in w))
    W = [[0.0, -w[2], w[1]], [w[2], 0.0, -w[0]], [-w[1], w[0], 0.0]]
    W2 = mat3_mul(W, W)
    s, c = (1.0, 0.5) if th < 1e-14 else (math.sin(th)/th, (1.0 - math.cos(th))/(th*th))
    return [[(1.0 if i == j else 0.0) + s*W[i][j] + c*W2[i][j] for j in range(3)] for i in range(3)]

def jacobi_eigs(A):
    n = len(A); M = [[float(A[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(50000):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(M[i][j]) > mx: mx, p, q = abs(M[i][j]), i, j
        if mx < 1e-13: break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0/(tau + math.sqrt(1+tau*tau))) if tau >= 0 else (-1.0/(-tau + math.sqrt(1+tau*tau)))
        c = 1.0 / math.sqrt(1 + t*t); s = t * c
        M[p][p], M[q][q], M[p][q], M[q][p] = app - t*apq, aqq + t*apq, 0.0, 0.0
        for r in range(n):
            if r != p and r != q:
                rp, rq = M[r][p], M[r][q]
                M[r][p] = M[p][r] = c*rp - s*rq; M[r][q] = M[q][r] = s*rp + c*rq
    return sorted(M[i][i] for i in range(n))

def gate_01():
    for a, b, c in [(0,0,0), (1,2,2), (3,-5,7), (-11,13,-17)]:
        d = 1 + a*a + b*b + c*c
        N = [[1+a*a-b*b-c*c, 2*(a*b-c), 2*(a*c+b)],
             [2*(a*b+c), 1-a*a+b*b-c*c, 2*(b*c-a)],
             [2*(a*c-b), 2*(b*c+a), 1-a*a-b*b+c*c]]
        assert mat3_mul(mat3_T(N), N) == [[d*d if i==j else 0 for j in range(3)] for i in range(3)]
        assert bareiss_det(N) == d**3
    k1, k2, k3, h, mx_h = 1.3, 2.7, 4.1, 1e-3, 0.0
    for s, idx in [([1,1,1],0), ([1,-1,-1],3), ([-1,1,-1],2), ([-1,-1,1],1)]:
        Rm = [[float(s[i]) if i==j else 0.0 for j in range(3)] for i in range(3)]
        H = [0.5*(k2*s[1]+k3*s[2]), 0.5*(k1*s[0]+k3*s[2]), 0.5*(k1*s[0]+k2*s[1])]
        assert sum(1 for v in H if v < 0) == idx
        def V(dth):
            R = mat3_mul(Rm, exp_so3(dth))
            return 0.5*(k1*(1-R[0][0]) + k2*(1-R[1][1]) + k3*(1-R[2][2]))
        v0 = V([0,0,0])
        for ax in range(3):
            def ev(st): v=[0,0,0]; v[ax]=st; return V(v)
            mx_h = max(mx_h, abs((-ev(2*h)+16*ev(h)-30*v0+16*ev(-h)-ev(-2*h))/(12*h*h) - H[ax]))
    assert mx_h < 1e-8
    th_n, th_h, arc_n, arc_h, dt = 1.99*math.pi, 1.99*math.pi, 0.0, 0.0, 0.002
    for _ in range(int(round(12.1/dt))):
        dn = -2.0*math.sin(0.5*th_n)*dt; th_n += dn; arc_n += abs(dn)
        dh = 2.0*math.sin(0.5*th_h)*dt; th_h += dh; arc_h += abs(dh)
    assert arc_n > 6.2 and arc_h < 0.05
    def cay_dd(v):
        v1, v2, v3 = [dd(x) for x in v]
        d = dd_add((1.0,0.0), dd_add(dd_mul(v1,v1), dd_add(dd_mul(v2,v2), dd_mul(v3,v3))))
        two, one = (2.0,0.0), (1.0,0.0)
        x1, x2, x3 = dd_mul(v1,v1), dd_mul(v2,v2), dd_mul(v3,v3)
        N = [[dd_sub(dd_sub(dd_add(one,x1),x2),x3), dd_mul(two,dd_sub(dd_mul(v1,v2),v3)), dd_mul(two,dd_add(dd_mul(v1,v3),v2))],
             [dd_mul(two,dd_add(dd_mul(v1,v2),v3)), dd_sub(dd_add(dd_sub(one,x1),x2),x3), dd_mul(two,dd_sub(dd_mul(v2,v3),v1))],
             [dd_mul(two,dd_sub(dd_mul(v1,v3),v2)), dd_mul(two,dd_add(dd_mul(v2,v3),v1)), dd_add(dd_sub(dd_sub(one,x1),x2),x3)]]
        return [[dd_div(N[i][j], d) for j in range(3)] for i in range(3)]
    R64, P64 = [[1.0 if i==j else 0.0 for j in range(3)] for i in range(3)], [1.2, -0.7, 2.3]
    Rdd, Pdd = [[(1.0,0.0) if i==j else (0.0,0.0) for j in range(3)] for i in range(3)], [dd(x) for x in P64]
    m0_64, m0_dd = list(P64), list(Pdd)
    e64 = edd = 0.0
    for st in range(500):
        w = [0.03*math.sin(0.07*st+0.1), 0.025*math.cos(0.05*st), -0.02*math.sin(0.11*st)]
        d = 1 + w[0]*w[0] + w[1]*w[1] + w[2]*w[2]
        F64 = [[(1+w[0]*w[0]-w[1]*w[1]-w[2]*w[2])/d, 2*(w[0]*w[1]-w[2])/d, 2*(w[0]*w[2]+w[1])/d],
               [2*(w[0]*w[1]+w[2])/d, (1-w[0]*w[0]+w[1]*w[1]-w[2]*w[2])/d, 2*(w[1]*w[2]-w[0])/d],
               [2*(w[0]*w[2]-w[1])/d, 2*(w[1]*w[2]+w[0])/d, (1-w[0]*w[0]-w[1]*w[1]+w[2]*w[2])/d]]
        R64 = mat3_mul(R64, F64); P64 = mat3_vec(mat3_T(F64), P64); m64 = mat3_vec(R64, P64)
        e64 = max(e64, math.sqrt(sum((m64[i]-m0_64[i])**2 for i in range(3))))
        Fd = cay_dd(w)
        Rdd = [[dd_add(dd_mul(Rdd[i][0],Fd[0][j]), dd_add(dd_mul(Rdd[i][1],Fd[1][j]), dd_mul(Rdd[i][2],Fd[2][j]))) for j in range(3)] for i in range(3)]
        Pdd = [dd_add(dd_mul(Fd[0][i],Pdd[0]), dd_add(dd_mul(Fd[1][i],Pdd[1]), dd_mul(Fd[2][i],Pdd[2]))) for i in range(3)]
        mdd = [dd_add(dd_mul(Rdd[i][0],Pdd[0]), dd_add(dd_mul(Rdd[i][1],Pdd[1]), dd_mul(Rdd[i][2],Pdd[2]))) for i in range(3)]
        df = [dd_sub(mdd[i], m0_dd[i]) for i in range(3)]
        edd = max(edd, dd_to_float(dd_sqrt(dd_add(dd_mul(df[0],df[0]), dd_add(dd_mul(df[1],df[1]), dd_mul(df[2],df[2]))))))
    assert math.log10(e64 / max(edd, 1e-34)) > 14.0
    print(f"[PASS] IVV-APPHODGE-V2-01 | FD4={mx_h:.2e} | arc={arc_n:.4f} vs {arc_h:.4f} | EP Float64={e64:.2e} D106={edd:.2e}")

def gate_02():
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    raw = [(-1,phi,0),(1,phi,0),(-1,-phi,0),(1,-phi,0),(0,-1,phi),(0,1,phi),(0,-1,-phi),(0,1,-phi),(phi,0,-1),(phi,0,1),(-phi,0,-1),(-phi,0,1)]
    verts = [(x/math.sqrt(x*x+y*y+z*z), y/math.sqrt(x*x+y*y+z*z), z/math.sqrt(x*x+y*y+z*z)) for x,y,z in raw]
    faces = [(0,11,5),(0,5,1),(0,1,7),(0,7,10),(0,10,11),(1,5,9),(5,11,4),(11,10,2),(10,7,6),(7,1,8),
             (3,9,4),(3,4,2),(3,2,6),(3,6,8),(3,8,9),(4,9,5),(2,4,11),(6,2,10),(8,6,7),(9,8,1)]
    phid = dd_mul((0.5,0.0), dd_add((1.0,0.0), dd_sqrt((5.0,0.0))))
    nphd = (-phid[0], -phid[1])
    rawd = [((-1.0,0.0),phid,(0.0,0.0)),((1.0,0.0),phid,(0.0,0.0)),((-1.0,0.0),nphd,(0.0,0.0)),((1.0,0.0),nphd,(0.0,0.0)),
            ((0.0,0.0),(-1.0,0.0),phid),((0.0,0.0),(1.0,0.0),phid),((0.0,0.0),(-1.0,0.0),nphd),((0.0,0.0),(1.0,0.0),nphd),
            (phid,(0.0,0.0),(-1.0,0.0)),(phid,(0.0,0.0),(1.0,0.0)),(nphd,(0.0,0.0),(-1.0,0.0)),(nphd,(0.0,0.0),(1.0,0.0))]
    vdd = []
    for x,y,z in rawd:
        n = dd_sqrt(dd_add(dd_mul(x,x), dd_add(dd_mul(y,y), dd_mul(z,z))))
        vdd.append((dd_div(x,n), dd_div(y,n), dd_div(z,n)))
    fdd = list(faces); tot_e = 0
    for k in range(4):
        V, F = len(verts), len(faces); w_cot, area_b, area_v = {}, [0.0]*V, [0.0]*V
        for a,b,c in faces:
            pa, pb, pc = verts[a], verts[b], verts[c]
            ab = (pb[0]-pa[0], pb[1]-pa[1], pb[2]-pa[2]); ac = (pc[0]-pa[0], pc[1]-pa[1], pc[2]-pa[2])
            fa = 0.5*math.sqrt((ab[1]*ac[2]-ab[2]*ac[1])**2 + (ab[2]*ac[0]-ab[0]*ac[2])**2 + (ab[0]*ac[1]-ab[1]*ac[0])**2)
            for v in (a,b,c): area_b[v] += fa/3.0
            for u,v1,v2 in ((a,b,c),(b,c,a),(c,a,b)):
                pu,p1,p2 = verts[u], verts[v1], verts[v2]
                u1 = (p1[0]-pu[0], p1[1]-pu[1], p1[2]-pu[2]); u2 = (p2[0]-pu[0], p2[1]-pu[1], p2[2]-pu[2])
                dot = u1[0]*u2[0]+u1[1]*u2[1]+u1[2]*u2[2]
                cn = math.sqrt((u1[1]*u2[2]-u1[2]*u2[1])**2 + (u1[2]*u2[0]-u1[0]*u2[2])**2 + (u1[0]*u2[1]-u1[1]*u2[0])**2)
                ek = (v1,v2) if v1 < v2 else (v2,v1)
                w_cot[ek] = w_cot.get(ek, 0.0) + 0.5*(dot/cn)
        tot_e += len(w_cot)
        for (u,v), w in w_cot.items():
            l2 = sum((verts[u][i]-verts[v][i])**2 for i in range(3))
            area_v[u] += 0.25*w*l2; area_v[v] += 0.25*w*l2
        assert min(w_cot.values()) > 0.33 and min(area_v) > 0.017
        vang = [(0.0,0.0)]*V; two_pi = dd_mul((2.0,0.0), DD_PI); sk = (0.0,0.0)
        for a,b,c in fdd:
            for u,v1,v2 in ((a,b,c),(b,c,a),(c,a,b)):
                pu,p1,p2 = vdd[u], vdd[v1], vdd[v2]
                u1 = tuple(dd_sub(p1[i],pu[i]) for i in range(3)); u2 = tuple(dd_sub(p2[i],pu[i]) for i in range(3))
                dot = dd_add(dd_mul(u1[0],u2[0]), dd_add(dd_mul(u1[1],u2[1]), dd_mul(u1[2],u2[2])))
                cr = (dd_sub(dd_mul(u1[1],u2[2]),dd_mul(u1[2],u2[1])), dd_sub(dd_mul(u1[2],u2[0]),dd_mul(u1[0],u2[2])), dd_sub(dd_mul(u1[0],u2[1]),dd_mul(u1[1],u2[0])))
                cn = dd_sqrt(dd_add(dd_mul(cr[0],cr[0]), dd_add(dd_mul(cr[1],cr[1]), dd_mul(cr[2],cr[2]))))
                vang[u] = dd_add(vang[u], dd_atan2(cn, dot))
        for u in range(V): sk = dd_add(sk, dd_sub(two_pi, vang[u]))
        gb = abs(dd_to_float(dd_sub(sk, dd_mul((4.0,0.0), DD_PI)))); assert gb < 1e-28
        if k == 1:
            L = [[0.0]*V for _ in range(V)]
            for (u,v), w in w_cot.items(): L[u][u]+=w; L[v][v]+=w; L[u][v]-=w; L[v][u]-=w
            iv, ib = [1.0/math.sqrt(a) for a in area_v], [1.0/math.sqrt(a) for a in area_b]
            ev = jacobi_eigs([[L[i][j]*iv[i]*iv[j] for j in range(V)] for i in range(V)])
            eb = jacobi_eigs([[L[i][j]*ib[i]*ib[j] for j in range(V)] for i in range(V)])
            assert abs(ev[1] - 2.0) < 1e-11 and abs(eb[1] - 1.999209) < 1e-4
        if k < 3:
            def sub(vs, fs, is_dd):
                vs = list(vs); mc = {}; nf = []
                def mp(i, j):
                    key = (i,j) if i<j else (j,i)
                    if key in mc: return mc[key]
                    if not is_dd:
                        p = [0.5*(vs[i][c]+vs[j][c]) for c in range(3)]; n = math.sqrt(sum(t*t for t in p))
                        vs.append(tuple(t/n for t in p))
                    else:
                        p = [dd_mul((0.5,0.0), dd_add(vs[i][c], vs[j][c])) for c in range(3)]
                        n = dd_sqrt(dd_add(dd_mul(p[0],p[0]), dd_add(dd_mul(p[1],p[1]), dd_mul(p[2],p[2]))))
                        vs.append(tuple(dd_div(t, n) for t in p))
                    mc[key] = len(vs)-1; return mc[key]
                for a,b,c in fs:
                    ab,bc,ca = mp(a,b), mp(b,c), mp(c,a)
                    nf.extend([(a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)])
                return vs, nf
            verts, faces = sub(verts, faces, False); vdd, fdd = sub(vdd, fdd, True)
    assert tot_e == 2550
    gold, Nn, ode64, odedd, rE, EB = (1+math.sqrt(5))/2, 64, 0.0, 0.0, 0.0, 0.0
    for idx in range(Nn):
        z = 1.0 - 2.0*(idx+0.5)/Nn; rxy = math.sqrt(max(0.0, 1.0-z*z)); ph = 2.0*math.pi*idx/gold
        x, y = rxy*math.cos(ph), rxy*math.sin(ph)
        A = [[0.0]*35 for _ in range(33)]; A[0][0], A[1][0], A[1][1] = 1.0, z, 1.0
        zdd = dd_sub((1.0,0.0), dd_div((2.0*(idx+0.5),0.0), (float(Nn),0.0)))
        omz = dd_sub((1.0,0.0), dd_mul(zdd, zdd))
        Add = [[(0.0,0.0)]*35 for _ in range(33)]; Add[0][0], Add[1][0], Add[1][1] = (1.0,0.0), zdd, (1.0,0.0)
        for l in range(2, 33):
            A[l][0] = ((2*l-1)*z*A[l-1][0] - (l-1)*A[l-2][0])/l
            Add[l][0] = dd_div(dd_sub(dd_mul((float(2*l-1),0.0), dd_mul(zdd, Add[l-1][0])), dd_mul((float(l-1),0.0), Add[l-2][0])), (float(l),0.0))
            for m in range(1, l+1):
                A[l][m] = z*A[l-1][m] + (l+m-1)*A[l-1][m-1]
                Add[l][m] = dd_add(dd_mul(zdd, Add[l-1][m]), dd_mul((float(l+m-1),0.0), Add[l-1][m-1]))
        C, S = [1.0]*33, [0.0]*33
        for m in range(1, 33): C[m], S[m] = C[m-1]*x - S[m-1]*y, C[m-1]*y + S[m-1]*x
        for l in range(1, 33):
            for m in range(l+1):
                lhs = (1-z*z)*A[l][m+2] - 2*(m+1)*z*A[l][m+1] + (l-m)*(l+m+1)*A[l][m]
                sc = abs((l-m)*(l+m+1)*A[l][m]) + abs(2*(m+1)*z*A[l][m+1]) + abs((1-z*z)*A[l][m+2]) + 1.0
                ode64 = max(ode64, abs(lhs)/sc)
                t1, t2, t3 = dd_mul(omz, Add[l][m+2]), dd_mul((float(2*(m+1)),0.0), dd_mul(zdd, Add[l][m+1])), dd_mul((float((l-m)*(l+m+1)),0.0), Add[l][m])
                ld = dd_add(dd_sub(t1, t2), t3)
                odedd = max(odedd, abs(dd_to_float(ld))/(abs(dd_to_float(t1))+abs(dd_to_float(t2))+abs(dd_to_float(t3))+1.0))
                for sgn in (False, True):
                    gx, gy, gz = (0.0,0.0,A[l][1]) if m==0 else ((m*S[m-1]*A[l][m], m*C[m-1]*A[l][m], S[m]*A[l][m+1]) if sgn else (m*C[m-1]*A[l][m], -m*S[m-1]*A[l][m], C[m]*A[l][m+1]))
                    rg = x*gx + y*gy + z*gz; ex, ey, ez = gx-rg*x, gy-rg*y, gz-rg*z
                    bx, by, bz = y*ez-z*ey, z*ex-x*ez, x*ey-y*ex; gn = math.sqrt(ex*ex+ey*ey+ez*ez)+1e-30
                    rE = max(rE, abs(x*ex+y*ey+z*ez)/gn); EB = max(EB, abs(ex*bx+ey*by+ez*bz)/(gn*gn))
    fact = [1]*26
    for i in range(1, 26): fact[i] = fact[i-1]*i
    for l in range(13):
        ap, am = Fraction(1), Fraction((-1)**l)
        for m in range(l+1):
            ex = Fraction(fact[l+m], (2**m)*fact[m]*fact[l-m])
            assert ap == ex and am == ((-1)**(l-m))*ex
            ap = Fraction((l-m)*(l+m+1), 2*(m+1))*ap; am = Fraction(-(l-m)*(l+m+1), 2*(m+1))*am
    print(f"[PASS] IVV-APPHODGE-V2-02 | 2550 edges | Pines ODE Float64={ode64:.2e} D106={odedd:.2e} | r.E={rE:.2e} E.B={EB:.2e}")

def snf_int(mat):
    m, n = len(mat), len(mat[0]) if mat else 0
    A = [[int(mat[i][j]) for j in range(n)] for i in range(m)]
    U = [[1 if i==j else 0 for j in range(m)] for i in range(m)]
    V = [[1 if i==j else 0 for j in range(n)] for i in range(n)]
    k = 0
    while k < m and k < n:
        while True:
            best = min(((abs(A[i][j]), i, j) for i in range(k,m) for j in range(k,n) if A[i][j] != 0), default=None)
            if not best: return U, A, V
            _, pi, pj = best
            if k != pi: A[k], A[pi] = A[pi], A[k]; U[k], U[pi] = U[pi], U[k]
            if k != pj:
                for r in range(m): A[r][k], A[r][pj] = A[r][pj], A[r][k]
                for r in range(n): V[r][k], V[r][pj] = V[r][pj], V[r][k]
            if A[k][k] < 0: A[k] = [-x for x in A[k]]; U[k] = [-x for x in U[k]]
            chg = False
            for i in range(k+1, m):
                if A[i][k]:
                    q = -(A[i][k] // A[k][k])
                    for j in range(n): A[i][j] += q*A[k][j]
                    for j in range(m): U[i][j] += q*U[k][j]
                    if A[i][k]: chg = True
            for j in range(k+1, n):
                if A[k][j]:
                    q = -(A[k][j] // A[k][k])
                    for i in range(m): A[i][j] += q*A[i][k]
                    for i in range(n): V[i][j] += q*V[i][k]
                    if A[k][j]: chg = True
            if chg: continue
            bad = next(((i,j) for i in range(k+1,m) for j in range(k+1,n) if A[i][j] % A[k][k]), None)
            if bad:
                i = bad[0]
                for j in range(n): A[k][j] += A[i][j]
                for j in range(m): U[k][j] += U[i][j]
                continue
            break
        k += 1
    return U, A, V

def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def gate_03():
    E = [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(1,5),(1,3),(1,4),(2,4),(2,5),(3,5)]
    T = [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,1),(1,2,4),(2,3,5),(3,4,1),(4,5,2),(5,1,3)]
    def bd1(es):
        D = [[0]*len(es) for _ in range(6)]
        for j,(u,v) in enumerate(es): D[u][j], D[v][j] = -1, 1
        return D
    def bd2(es, ts):
        D = [[0]*len(ts) for _ in range(len(es))]
        for j,(a,b,c) in enumerate(ts):
            for i,e in enumerate(es):
                if e in ((a,b),(b,c),(c,a)): D[i][j] = 1
                elif e in ((b,a),(c,b),(a,c)): D[i][j] = -1
        return D
    for nm, es, ts, eb, et in [("K0",[],[],[6,0,0],[]), ("K1",E[:10],[],[1,5,0],[]), ("K2",E,T[:9],[1,1,0],[]), ("K3",E,T,[1,0,0],[2])]:
        r1 = r2 = 0; tor = []
        if es:
            d1 = bd1(es); U, D, V = snf_int(d1)
            assert abs(bareiss_det(U)) == 1 and abs(bareiss_det(V)) == 1 and mm(mm(U, d1), V) == D
            r1 = sum(1 for i in range(min(len(D),len(D[0]))) if D[i][i] != 0)
        if ts:
            d2 = bd2(es, ts); U, D, V = snf_int(d2)
            assert abs(bareiss_det(U)) == 1 and abs(bareiss_det(V)) == 1 and mm(mm(U, d2), V) == D
            dg = [D[i][i] for i in range(min(len(D),len(D[0]))) if D[i][i] != 0]
            r2 = len(dg); tor = [x for x in dg if x > 1]
        assert [6-r1, len(es)-r1-r2, len(ts)-r2] == eb and tor == et
    d2_k3 = bd2(E,T); d2T = [[d2_k3[j][i] for j in range(15)] for i in range(10)]
    Uc, Dc, Vc = snf_int(d2T)
    assert abs(bareiss_det(Uc))==1 and abs(bareiss_det(Vc))==1 and mm(mm(Uc,d2T),Vc)==Dc
    assert [Dc[i][i] for i in range(10)] == [1]*9 + [2]
    print("[PASS] IVV-APPHODGE-V2-03 | SNF(d2)=[1^9,2], SNF(delta1)=[1^9,2] -> H1=H2=Z/2Z")

def gate_04():
    poly = [(0,0),(4,0),(6,2),(3,4),(1,4),(0,3)]
    tris = [(poly[0], poly[j], poly[j+1]) for j in range(1,5)]
    def sh(p): return sum(Fraction(p[i][0]*p[(i+1)%len(p)][1] - p[(i+1)%len(p)][0]*p[i][1], 2) for i in range(len(p)))
    assert [sh(list(t)) for t in tris] == [Fraction(4), Fraction(9), Fraction(4), Fraction(3,2)]
    assert sh(poly) == Fraction(37, 2)
    def fl(p, q): return Fraction((p[0]+q[0])*(q[1]-p[1])) - Fraction((p[1]+q[1])*(q[0]-p[0]), 2)
    for j in (2,3,4): assert fl(poly[0], poly[j]) + fl(poly[j], poly[0]) == 0
    assert sum(fl(a,b)+fl(b,c)+fl(c,a) for a,b,c in tris) == Fraction(111, 2)
    def wind(pts, q):
        w = 0
        for i in range(len(pts)):
            x1,y1 = pts[i]; x2,y2 = pts[(i+1)%len(pts)]; det = (x2-x1)*(q[1]-y1)-(y2-y1)*(q[0]-x1)
            if y1 <= q[1] < y2 and det > 0: w += 1
            elif y2 <= q[1] < y1 and det < 0: w -= 1
        return w
    assert wind(poly,(2,2)) == 1 and wind(poly,(7,2)) == 0
    def menc(k, x, y, z): return 0 if k==0 else (x&1)+2*(y&1)+4*(z&1)+8*menc(k-1,x>>1,y>>1,z>>1)
    def mdec(k, m): return (sum(((m>>(3*i))&1)<<i for i in range(k)), sum(((m>>(3*i+1))&1)<<i for i in range(k)), sum(((m>>(3*i+2))&1)<<i for i in range(k)))
    vecs = [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1023,1023,1023),(512,256,128),(341,682,1023),(1023,0,511),(73,419,887),(999,123,456),(17,1001,33),(618,381,777)]
    for x,y,z in vecs:
        m = menc(10,x,y,z); assert 0 <= m < (1<<30) and mdec(10,m) == (x,y,z)
    print("[PASS] IVV-APPHODGE-V2-04 | Area=37/2, Flux=111/2, Wind=1/0, Morton-30=12/12")

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--run-lean", action="store_true")
    a = p.parse_args()
    gate_01(); gate_02(); gate_03(); gate_04()
    if a.run_lean:
        rc = subprocess.run("lake build && lake exe applied_hodge_vol2_audit && lake env leanchecker -v AppliedHodgeVol2", shell=True).returncode
        if rc: sys.exit(rc)
    print("\nALL 4/4 IV&V GATES (IVV-APPHODGE-V2-01..04) PASSED.")

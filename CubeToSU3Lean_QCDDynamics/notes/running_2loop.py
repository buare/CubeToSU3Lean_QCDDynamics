"""兩圈的標準模型耦合跑動：用 α 和 α_s 當輸入，要求三條線交在一點，反推 sin²θ_W。
對照 RUNNING_38.md §2 的一圈值 0.2076 與「兩圈約 0.21 出頭（憑記憶）」。"""
import math
ainv_em, a_s, MZ = 127.930, 0.1180, 91.1880
b1 = (41/10, -19/6, -7)
b2 = ((199/50, 27/10, 44/5), (9/10, 35/6, 12), (11/10, 9/2, -26))
cy = (17/10, 3/2, 2)

def rhs(t, y, loops, yuk):
    a = [1/y[0], 1/y[1], 1/y[2]]
    yt2 = y[3]**2 if yuk else 0.0
    d = []
    for i in range(3):
        v = -b1[i]/(2*math.pi)
        if loops == 2:
            v -= sum(b2[i][j]*a[j] for j in range(3))/(8*math.pi**2)
            v += cy[i]*yt2/(32*math.pi**3)
        d.append(v)
    g = [math.sqrt(4*math.pi*x) for x in a]
    dyt = y[3]/(16*math.pi**2)*(4.5*y[3]**2 - 8*g[2]**2 - 2.25*g[1]**2 - 0.85*g[0]**2) if yuk else 0.0
    return d + [dyt]

def run(s2, loops, yuk, yt0=0.99, tmax=math.log(1e19/MZ), n=4000):
    y = [0.6*(1-s2)*ainv_em, s2*ainv_em, 1/a_s, yt0]
    h = tmax/n; t = 0.0; traj = [(t, y[:])]
    for _ in range(n):
        k1 = rhs(t, y, loops, yuk)
        k2 = rhs(t+h/2, [y[i]+h/2*k1[i] for i in range(4)], loops, yuk)
        k3 = rhs(t+h/2, [y[i]+h/2*k2[i] for i in range(4)], loops, yuk)
        k4 = rhs(t+h, [y[i]+h*k3[i] for i in range(4)], loops, yuk)
        y = [y[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(4)]
        t += h; traj.append((t, y[:]))
    return traj

def mismatch(s2, loops, yuk):
    tr = run(s2, loops, yuk)
    for (t0, y0), (t1, y1) in zip(tr, tr[1:]):
        f0, f1 = y0[0]-y0[1], y1[0]-y1[1]
        if f0*f1 <= 0:
            w = f0/(f0-f1); t = t0+w*(t1-t0)
            a12 = y0[1]+w*(y1[1]-y0[1]); a3 = y0[2]+w*(y1[2]-y0[2])
            return a3-a12, t, a12
    raise RuntimeError

def solve(loops, yuk):
    lo, hi = 0.19, 0.24
    for _ in range(60):
        mid = (lo+hi)/2
        if mismatch(lo, loops, yuk)[0]*mismatch(mid, loops, yuk)[0] <= 0: hi = mid
        else: lo = mid
    m, t, a = mismatch(mid, loops, yuk)
    return mid, math.log10(MZ*math.exp(t)), a

for name, loops, yuk in [("一圈", 1, False), ("兩圈（只有規範）", 2, False), ("兩圈（加頂夸克湯川）", 2, True)]:
    s2, lm, a = solve(loops, yuk)
    print(f"{name}: sin²θ_W = {s2:.4f}, log10 M_U = {lm:.2f}, 1/α_U = {a:.1f}")
r1 = solve(1, False)[0]
assert abs(r1-0.2076) < 0.0005, r1
# 量到的 sin²θ_W 下，α1 = α2 交點處 α3 和它們差多少
for loops, yuk in [(1, False), (2, True)]:
    m, t, a = mismatch(0.23129, loops, yuk)
    print(f"loops={loops}: s2=0.23129 時 α1=α2 在 10^{math.log10(MZ*math.exp(t)):.2f} GeV，1/α3 − 1/α12 = {m:.2f}")

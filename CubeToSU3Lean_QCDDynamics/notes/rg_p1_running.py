#!/usr/bin/env python3
"""
rg_p1_running.py  (2026-12-23)

一圈重整化群跑動：湯川矩陣 Y_u, Y_d, Y_e 與微中子 Weinberg 算符係數 κ（3x3 複對稱矩陣）。
目的：P1（sin²θ12 = 0.3184，TM1 加 sin²θ13 = 0.02191）若是在高能尺度 Λ 成立，
跑到 M_Z 之後 sin²θ12 變多少，和 JUNO 目標誤差 ±0.0016 比較。

方程（一圈，t = ln μ，16π² d/dt）取自：
  S. Antusch, M. Drees, J. Kersten, M. Lindner, M. Ratz, PLB 519 (2001) 238, hep-ph/0108005
     （κ 的一圈方程，標準模型 C = -3/2）
  P.H. Chankowski, Z. Pluciennik, PLB 316 (1993) 312；K.S. Babu, C.N. Leung, J. Pantaleone,
     PLB 319 (1993) 191（MSSM 的 C = 1 與早期式）
  S. Antusch, J. Kersten, M. Lindner, M. Ratz, NPB 674 (2003) 401, hep-ph/0305273
     （混合角的解析一圈式，用來交叉核對）
  S. Antusch, J. Kersten, M. Lindner, M. Ratz, M.A. Schmidt, JHEP 0503 (2005) 024,
     hep-ph/0501272（REAP 的附錄：同一套方程與 λ 的規範化 V = (λ/4)(H†H)²）

  16π² dκ/dt = C[(Y_e†Y_e)^T κ + κ (Y_e†Y_e)] + α_κ κ
     SM:   C = -3/2,  α_κ = -3 g2² + 2T + λ,   T = Tr(3Yu†Yu + 3Yd†Yd + Ye†Ye)
     MSSM: C = 1,     α_κ = -(6/5) g1² - 6 g2² + 6 Tr(Yu†Yu)
  m_ν ∝ κ（整體比例不影響角度）。

做法（每一步都在輸出裡標明）：
  1. 從 M_Z 把規範耦合、湯川、λ 往上跑到 Λ（MSSM：M_Z→M_S 用 SM，M_S 處用 tanβ 匹配，再往上用 MSSM）。
  2. 在 Λ 放一個嚴格 TM1 的 κ（第一直行 |U_i1|² = (2/3, 1/6, 1/6)），Majorana 相位 α21、α31 是自由輸入。
  3. 整個系統（含 κ 矩陣）往下跑回 M_Z。
  4. 調 Λ 處的三個質量和 TM1 的兩個參數 (θ, φ)，使 M_Z 處的 Δm²21、Δm²31(或32)、sin²θ13 = 0.02191、
     sin²θ23、最輕質量等於指定值。於是「低能 θ13 代進 TM1 式」正好是 0.3184，
     Δ = sin²θ12(M_Z) - 0.3184 就是跑動對 P1 的修正。
  5. 交叉核對：(a) 一圈的精確解 κ_fg(low) = r·J_f·J_g·κ_fg(high)（Y_e 對角時成立）；
     (b) Antusch 等 2003 的領頭對數式 Δθ12 ≈ (C/32π²) sin2θ12 s23² |m1 + m2 e^{iα21}|²/Δm²21 ∫y_τ² dt。

簡化（照實寫在筆記）：一圈；Y_u、Y_d 取對角（一圈時它們只以跡進入 κ 和 Y_e 的方程，CKM 無影響）；
從 M_Z 起就是六味夸克、沒有頂夸克門檻；M_S 處只做樹圖匹配，不含 tanβ 增強的閾修正；
Λ 以上或 Λ 與 M_Z 之間沒有重的右手微中子（若有，Y_ν 會另外貢獻，這裡不算）。
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

PI16 = 16*np.pi**2

# ---------------- 輸入（M_Z 處，MS-bar）----------------
MZ = 91.1876
v = 246.22
alpha_em_inv = 127.93          # 同 running_2loop.py
sw2 = 0.23129
alpha_s = 0.1180
# 費米子跑動質量 @ M_Z（GeV），Xing, Zhang, Zhou, PRD 86 (2012) 013013 的典型值
m_up = (1.38e-3, 0.638, 172.1)
m_dn = (2.82e-3, 0.0574, 2.86)
m_le = (0.4866e-3, 0.10272, 1.7462)
mh = 125.25
# 微中子低能輸入（NuFIT 5.2 附近的值，同 DYNAMICS_STEP2 用的 Δm²）
DM21 = 7.49e-5
DM31_NO = 2.513e-3
DM32_IO = -2.484e-3
S13_TARGET = 0.02191           # P1 中心對應的 sin²θ13（DYNAMICS_STEP2 §4.4）
P1 = 1 - 2/(3*(1-S13_TARGET))  # = 0.31840
JUNO = 0.0016

e2 = 4*np.pi/alpha_em_inv
g2_0 = np.sqrt(e2/sw2)
gy_0 = np.sqrt(e2/(1-sw2))
g1_0 = np.sqrt(5/3)*gy_0
g3_0 = np.sqrt(4*np.pi*alpha_s)
lam_0 = 2*mh**2/v**2           # V = (λ/4)(H†H)² 的規範化
yu0 = np.sqrt(2)*np.array(m_up)/v
yd0 = np.sqrt(2)*np.array(m_dn)/v
ye0 = np.sqrt(2)*np.array(m_le)/v

# ---------------- 狀態向量 ----------------
# [g1,g2,g3, λ, Yu(18), Yd(18), Ye(18), κ(18), Iτ-like integrals(3)]
def pack(g, lam, Yu, Yd, Ye, K, I):
    f = lambda M: np.concatenate([M.real.ravel(), M.imag.ravel()])
    return np.concatenate([g, [lam], f(Yu), f(Yd), f(Ye), f(K), I])

def unpack(y):
    g = y[0:3]; lam = y[3]
    def M(i): return (y[i:i+9] + 1j*y[i+9:i+18]).reshape(3, 3)
    return g, lam, M(4), M(22), M(40), M(58), y[76:79]

def beta(t, y, model):
    g, lam, Yu, Yd, Ye, K, I = unpack(y)
    g1, g2, g3 = g
    H = lambda Y: Y.conj().T @ Y
    hu, hd, he = H(Yu), H(Yd), H(Ye)
    if model == "SM":
        b = np.array([41/10, -19/6, -7])
        T = np.trace(3*hu + 3*hd + he).real
        dYu = Yu @ (1.5*hu - 1.5*hd + T*np.eye(3) - (17/20*g1**2 + 9/4*g2**2 + 8*g3**2)*np.eye(3))
        dYd = Yd @ (1.5*hd - 1.5*hu + T*np.eye(3) - (1/4*g1**2 + 9/4*g2**2 + 8*g3**2)*np.eye(3))
        dYe = Ye @ (1.5*he + T*np.eye(3) - (9/4*g1**2 + 9/4*g2**2)*np.eye(3))
        gy2 = 3/5*g1**2
        dlam = (6*lam**2 - 3*lam*(3*g2**2 + gy2) + 3*g2**4 + 1.5*(gy2 + g2**2)**2
                + 4*lam*T - 8*np.trace(3*hu@hu + 3*hd@hd + he@he).real)
        C = -1.5
        aK = -3*g2**2 + 2*T + lam
    else:
        b = np.array([33/5, 1, -3])
        Tu = np.trace(hu).real; Td = np.trace(3*hd + he).real
        dYu = Yu @ (3*hu + hd + 3*Tu*np.eye(3) - (13/15*g1**2 + 3*g2**2 + 16/3*g3**2)*np.eye(3))
        dYd = Yd @ (3*hd + hu + Td*np.eye(3) - (7/15*g1**2 + 3*g2**2 + 16/3*g3**2)*np.eye(3))
        dYe = Ye @ (3*he + Td*np.eye(3) - (9/5*g1**2 + 3*g2**2)*np.eye(3))
        dlam = 0.0
        C = 1.0
        aK = -6/5*g1**2 - 6*g2**2 + 6*Tu
    dg = b*g**3
    dK = C*(he.T @ K + K @ he) + aK*K
    dI = C*np.real(np.diag(he))       # ∫ C y_f² dt，用來核對精確解
    return pack(dg, dlam, dYu, dYd, dYe, dK, dI)/PI16

def integrate(y0, t0, t1, model):
    s = solve_ivp(beta, (t0, t1), y0, args=(model,), method="DOP853", rtol=1e-11, atol=1e-14)
    assert s.success, s.message
    return s.y[:, -1]

def couplings_at(Lam, model, tanb=None, MS=1e3):
    """往上跑：回傳 Λ 處的耦合（κ 位置填 0）。"""
    y = pack(np.array([g1_0, g2_0, g3_0]), lam_0, np.diag(yu0).astype(complex),
             np.diag(yd0).astype(complex), np.diag(ye0).astype(complex), np.zeros((3, 3), complex), np.zeros(3))
    if model == "SM":
        return integrate(y, np.log(MZ), np.log(Lam), "SM")
    y = integrate(y, np.log(MZ), np.log(MS), "SM")
    g, lam, Yu, Yd, Ye, K, I = unpack(y)
    cb = 1/np.sqrt(1+tanb**2); sb = tanb*cb
    y = pack(g, lam, Yu/sb, Yd/cb, Ye/cb, K, I)
    return integrate(y, np.log(MS), np.log(Lam), "MSSM")

def run_down(yLam, KLam, Lam, model, tanb=None, MS=1e3):
    """把 κ 放進去，整個系統往下跑到 M_Z；回傳 κ(M_Z) 和 ∫C y_f² dt。"""
    g, lam, Yu, Yd, Ye, _, _ = unpack(yLam)
    y = pack(g, lam, Yu, Yd, Ye, KLam.astype(complex), np.zeros(3))
    if model == "SM":
        y = integrate(y, np.log(Lam), np.log(MZ), "SM")
    else:
        y = integrate(y, np.log(Lam), np.log(MS), "MSSM")
        g, lam, Yu, Yd, Ye, K, I = unpack(y)
        cb = 1/np.sqrt(1+tanb**2); sb = tanb*cb
        y = pack(g, lam, Yu*sb, Yd*cb, Ye*cb, K*sb**2, I)
        y = integrate(y, np.log(MS), np.log(MZ), "SM")
    g, lam, Yu, Yd, Ye, K, I = unpack(y)
    return K, I

def rescaling(Lam, model, tanb=None, MS=1e3):
    """一圈精確解：κ(MZ) = r · J κ(Λ) J，J = diag(exp(+∫_{MZ}^{Λ} C y_f² dt/16π²) 的倒數...)。
    用一個單位 κ 跑一次就能讀出 J 和 r（Y_e 對角，κ 的方程逐元素可分）。"""
    yL = couplings_at(Lam, model, tanb, MS)
    K1 = np.ones((3, 3))
    K, I = run_down(yL, K1, Lam, model, tanb, MS)
    # dI/dt = C y²/16π²，從 Λ 跑到 MZ 時 I = -∫_{MZ}^{Λ} C y² dt/16π²；κ_fg ∝ exp(I_f + I_g)
    J = np.exp(I)
    r = (K[0, 0]/J[0]**2).real
    assert np.allclose(K.real, r*np.outer(J, J), rtol=1e-8), "精確解核對失敗"
    return yL, J, r

# ---------------- 混合矩陣工具 ----------------
def U_pdg(s12sq, s13sq, s23sq, d, a21=0.0, a31=0.0):
    s12, s13, s23 = np.sqrt([s12sq, s13sq, s23sq]); c12, c13, c23 = np.sqrt([1-s12sq, 1-s13sq, 1-s23sq])
    e = np.exp(1j*d)
    V = np.array([[c12*c13, s12*c13, s13/e],
                  [-s12*c23 - c12*s23*s13*e, c12*c23 - s12*s23*s13*e, s23*c13],
                  [s12*s23 - c12*c23*s13*e, -c12*s23 - s12*c23*s13*e, c23*c13]])
    return V @ np.diag([1, np.exp(1j*a21/2), np.exp(1j*a31/2)])

def params_from_U(U):
    s13sq = abs(U[0, 2])**2
    s12sq = abs(U[0, 1])**2/(1-s13sq); s23sq = abs(U[1, 2])**2/(1-s13sq)
    J = np.imag(U[0, 0]*U[1, 1]*np.conj(U[0, 1])*np.conj(U[1, 0]))
    s12, s13, s23 = np.sqrt([s12sq, s13sq, s23sq]); c12, c13, c23 = np.sqrt([1-s12sq, 1-s13sq, 1-s23sq])
    cosd = (s12**2*s23**2 + c12**2*c23**2*s13**2 - abs(U[2, 0])**2)/(2*s12*s23*c12*c23*s13)
    sind = J/(c12*s12*c23*s23*c13**2*s13)
    d = np.arctan2(sind, np.clip(cosd, -1, 1)) % (2*np.pi)
    a21 = 2*(np.angle(U[0, 1]) - np.angle(U[0, 0]))
    a31 = 2*(np.angle(U[0, 2]) - np.angle(U[0, 0]) + d)
    return dict(s12=s12sq, s13=s13sq, s23=s23sq, d=d, a21=a21 % (4*np.pi), a31=a31 % (4*np.pi))

def takagi(M, ordering):
    """M = U* diag(m) U†；回傳 m、U（欄依 1,2,3 排）。"""
    w, V = np.linalg.eigh(M.conj().T @ M)
    m = np.sqrt(np.clip(w, 0, None))
    d = np.diag(V.T @ M @ V)
    V = V @ np.diag(np.exp(-1j*np.angle(d)/2))
    o = np.argsort(m)
    if ordering == "IO":
        o = o[[1, 2, 0]]          # 最輕的是 ν3
    return m[o], V[:, o]

UTB = np.array([[2/np.sqrt(6), 1/np.sqrt(3), 0],
                [-1/np.sqrt(6), 1/np.sqrt(3), -1/np.sqrt(2)],
                [-1/np.sqrt(6), 1/np.sqrt(3), 1/np.sqrt(2)]])

def tm1_U(th, ph, a21, a31):
    R = np.array([[1, 0, 0], [0, np.cos(th), np.sin(th)*np.exp(-1j*ph)], [0, -np.sin(th)*np.exp(1j*ph), np.cos(th)]])
    p = params_from_U(UTB @ R)
    return U_pdg(p["s12"], p["s13"], p["s23"], p["d"], a21, a31), p

def mnu(masses, U):
    return U.conj() @ np.diag(masses) @ U.conj().T

# ---------------- 擬合 ----------------
def low_from_high(x, a21, a31, J, r, ordering):
    m = np.abs(x[0:3]); U, phigh = tm1_U(x[3], x[4], a21, a31)
    Mlow = r*np.diag(J) @ mnu(m, U) @ np.diag(J)
    ml, Ul = takagi(Mlow, ordering)
    return ml, params_from_U(Ul), phigh

def solve_case(mlight, s23t, branch, a21, a31, J, r, ordering):
    """找 Λ 處的 TM1 參數，使 M_Z 處的觀測量等於目標。branch = ±1 選 δ 在上半或下半。"""
    if ordering == "NO":
        m1 = mlight; m2 = np.sqrt(m1**2 + DM21); m3 = np.sqrt(m1**2 + DM31_NO)
    else:
        m3 = mlight; m2 = np.sqrt(m3**2 - DM32_IO); m1 = np.sqrt(m2**2 - DM21)
    th0 = np.arcsin(np.sqrt(3*S13_TARGET))
    x0 = np.array([m1, m2, m3, th0, branch*np.pi/2])/np.array([1, 1, 1, 1, 1])
    x0[:3] /= r
    def res(x):
        ml, p, _ = low_from_high(x, a21, a31, J, r, ordering)
        out = [(ml[1]**2 - ml[0]**2)/DM21 - 1]
        if ordering == "NO":
            out += [(ml[2]**2 - ml[0]**2)/DM31_NO - 1, (ml[0] - mlight)/1e-3]
        else:
            out += [(ml[2]**2 - ml[1]**2)/DM32_IO - 1, (ml[2] - mlight)/1e-3]
        out += [(p["s13"] - S13_TARGET)/1e-4, (p["s23"] - s23t)/1e-3]
        return out
    best = None
    for k in range(6):
        xs = x0 if k == 0 else x0*(1 + 0.05*np.random.default_rng(k).normal(size=5))
        f = least_squares(res, xs, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        if best is None or f.cost < best.cost:
            best = f
        if f.cost < 1e-16:
            break
    ml, p, ph = low_from_high(best.x, a21, a31, J, r, ordering)
    return dict(ok=best.cost < 1e-12, ml=ml, low=p, high=ph, x=best.x)

def leading_log(case, Iint):
    """Antusch 等 2003：Δθ12 ≈ (1/32π²)·(Σ_seg C ∫y_τ²dt)·sin2θ12 s23² |m1+m2 e^{iα21}|²/Δm²21（取低能值）。
    Iint[2] = -(1/16π²)Σ C∫y_τ² dt（run_down 的定義），所以 Δθ12 ≈ -(Iint[2]/2)·...。"""
    p = case["low"]; m = case["ml"]
    th = np.arcsin(np.sqrt(p["s12"]))
    F = abs(m[0] + m[1]*np.exp(1j*p["a21"]))**2/DM21
    dth = -(Iint/2)*np.sin(2*th)*p["s23"]*F
    return np.sin(2*th)*dth

# ---------------- 主程式 ----------------
if __name__ == "__main__":
    np.set_printoptions(precision=5, suppress=True)
    def hr(s): print("\n" + "="*8 + " " + s)

    hr("0. 輸入")
    print(f"g1(GUT)={g1_0:.4f} g2={g2_0:.4f} g3={g3_0:.4f} λ={lam_0:.4f}  y_τ(MZ)={ye0[2]:.5f} y_t(MZ)={yu0[2]:.4f}")
    print(f"P1 = 1 - 2/(3 cos²θ13) at sin²θ13 = {S13_TARGET} → {P1:.5f}；JUNO 目標誤差 ±{JUNO}")

    hr("1. 精確解核對（κ 矩陣 ODE 對比 κ(low) = r·J κ(Λ) J）")
    scenarios = [("SM", 2e16, None), ("SM", 1e12, None),
                 ("MSSM", 2e16, 5), ("MSSM", 2e16, 10), ("MSSM", 2e16, 30), ("MSSM", 2e16, 50),
                 ("MSSM", 1e12, 10), ("MSSM", 1e12, 50)]
    RS = {}
    for model, Lam, tb in scenarios:
        yL, J, r = rescaling(Lam, model, tb)
        RS[(model, Lam, tb)] = (yL, J, r)
        g, lam, Yu, Yd, Ye, _, _ = unpack(yL)
        lab = f"{model:4s} Λ={Lam:.0e}" + (f" tanβ={tb}" if tb else "")
        print(f"{lab:28s} J = ({J[0]:.6f}, {J[1]:.6f}, {J[2]:.6f})  J_τ/J_e - 1 = {J[2]/J[0]-1:+.2e}  r = {r:.3f}"
              f"  y_τ(Λ) = {abs(Ye[2,2]):.4f}")
    print("（κ 矩陣的完整 ODE 和逐元素精確解在 1e-8 內一致；角度只由 J_τ/J_e、J_μ/J_e 決定）")

    # 隨機 κ 的一次完整核對：完整 ODE 直接算角度 vs 精確解
    rng = np.random.default_rng(1)
    A = rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3)); Kr = (A + A.T)*0.03
    yL, J, r = RS[("MSSM", 2e16, 30)]
    Kode, _ = run_down(yL, Kr, 2e16, "MSSM", 30)
    print("隨機複對稱 κ（MSSM tanβ=30）：|ODE - r J κ J|_max =", f"{np.max(np.abs(Kode - r*np.diag(J)@Kr@np.diag(J))):.1e}")

    hr("2. 跑動對 P1 的修正：Δ = sin²θ12(M_Z) - 0.3184（低能 θ13 = 0.02191、Δm² 已擬合到實驗值）")
    print("Majorana 相位 α21、α31 在 Λ 處給定；表內是 α21 = α31 = 0（θ12 跑最多）和掃描 α21（8 個值）、α31（0、π）後的範圍。")
    lights = [0.0, 0.005, 0.01, 0.02, 0.03, 0.05, 0.1]
    grid = np.linspace(0, 2*np.pi, 9)[:-1]
    summary = []
    for key in [("SM", 2e16, None), ("SM", 1e12, None), ("MSSM", 2e16, 5), ("MSSM", 2e16, 10), ("MSSM", 2e16, 30), ("MSSM", 2e16, 50),
                ("MSSM", 1e12, 10), ("MSSM", 1e12, 50)]:
        yL, J, r = RS[key]
        model, Lam, tb = key
        lab = f"{model} Λ={Lam:.0e}" + (f" tanβ={tb}" if tb else "")
        for ordering in ("NO", "IO"):
            print(f"\n-- {lab}，{ordering}，sin²θ23 = 0.50，δ ≈ 270° 那一支（另一支見第 3 節）")
            print(" 最輕質量  Σm(meV)   Δ(α21=0)   領頭對數式   |Δ|/0.0016   掃相位後 Δ 範圍")
            for ml in lights:
                c0 = solve_case(ml, 0.5, +1, 0.0, 0.0, J, r, ordering)
                if not c0["ok"]:
                    print(f" {ml*1e3:6.1f} meV   擬合失敗：在 Λ 處找不到嚴格 TM1 使 M_Z 的資料吻合（或沒收斂）。"
                          "前一列已遠超 JUNO 誤差，更重的質量略過")
                    break
                d0 = c0["low"]["s12"] - P1
                ll = leading_log(c0, np.log(J[2]/J[0]))
                ds = []
                for a21 in grid:
                    for a31 in (0.0, np.pi):
                        c = solve_case(ml, 0.5, +1, a21, a31, J, r, ordering)
                        if c["ok"]:
                            ds.append(c["low"]["s12"] - P1)
                ds = np.array(ds)
                Sm = c0["ml"].sum()*1e3
                print(f" {ml*1e3:6.1f} meV  {Sm:7.1f}   {d0:+.2e}   {ll:+.2e}    {abs(d0)/JUNO:7.3f}"
                      f"     [{ds.min():+.1e}, {ds.max():+.1e}]")
                summary.append((lab, ordering, ml, Sm, d0, ds.min(), ds.max()))

    hr("3. θ23 與 δ 支的影響（SM 與 MSSM tanβ=30，Λ = 2e16，NO，最輕質量 50 meV，α21 = 0）")
    for key in [("SM", 2e16, None), ("MSSM", 2e16, 30)]:
        yL, J, r = RS[key]
        for s23t in (0.45, 0.50, 0.55):
            row = []
            for br in (+1, -1):
                c = solve_case(0.05, s23t, br, 0.0, 0.0, J, r, "NO")
                row.append(f"δ={np.degrees(c['low']['d']):6.1f}°: Δ={c['low']['s12']-P1:+.2e}" if c["ok"] else "擬合失敗")
            print(f" {key[0]:4s} sin²θ23={s23t}:  " + "   ".join(row))

    hr("4. 高能端的 TM1 和低能端的 TM1 關係各差多少（同一點：SM，Λ=2e16，NO，50 meV，α21=0）")
    yL, J, r = RS[("SM", 2e16, None)]
    c = solve_case(0.05, 0.5, +1, 0.0, 0.0, J, r, "NO")
    hi, lo = c["high"], c["low"]
    print(f" Λ 處：sin²θ12 = {hi['s12']:.5f}  sin²θ13 = {hi['s13']:.5f}  TM1 式 = {1-2/(3*(1-hi['s13'])):.5f}")
    print(f" M_Z 處：sin²θ12 = {lo['s12']:.5f}  sin²θ13 = {lo['s13']:.5f}  TM1 式 = {1-2/(3*(1-lo['s13'])):.5f}")
    print(f" θ13 的跑動：Δsin²θ13 = {lo['s13']-hi['s13']:+.1e}；|U_e1|²(M_Z) = {(1-lo['s12'])*(1-lo['s13']):.5f}（TM1 是 2/3）")

    hr("5. 跑動修正剛好等於 JUNO 誤差（|Δ| = 0.0016，α21 = 0 最壞情形）時的最輕質量")
    def crossing(key, ordering):
        yL, J, r = RS[key]
        f = lambda m: abs(solve_case(m, 0.5, +1, 0.0, 0.0, J, r, ordering)["low"]["s12"] - P1) - JUNO
        if f(0.0) > 0:
            return None
        lo, hi = 0.0, 0.2
        for _ in range(40):
            mid = (lo + hi)/2
            if f(mid) < 0: lo = mid
            else: hi = mid
        return hi
    for key in [("SM", 2e16, None), ("SM", 1e12, None), ("MSSM", 2e16, 5), ("MSSM", 2e16, 10), ("MSSM", 1e12, 10),
                ("MSSM", 2e16, 30), ("MSSM", 2e16, 50)]:
        lab = f"{key[0]} Λ={key[1]:.0e}" + (f" tanβ={key[2]}" if key[2] else "")
        out = []
        for ordering in ("NO", "IO"):
            mc = crossing(key, ordering)
            if mc is None:
                out.append(f"{ordering}: 最輕質量 = 0 時已超過")
            else:
                ml, _ = solve_case(mc, 0.5, +1, 0.0, 0.0, RS[key][1], RS[key][2], ordering)["ml"], None
                out.append(f"{ordering}: 最輕質量 {mc*1e3:.1f} meV（Σm = {ml.sum()*1e3:.0f} meV）")
        print(f" {lab:24s} " + "；".join(out))

    hr("6. 一句話")
    def worst(lab_pred):
        rows = [s for s in summary if lab_pred(s)]
        return max(max(abs(s[5]), abs(s[6])) for s in rows)
    for lab in sorted(set(s[0] for s in summary), key=lambda x: (x[:2] != "SM", x)):
        for ordering in ("NO", "IO"):
            rows = [s for s in summary if s[0] == lab and s[1] == ordering]
            msg = "  ".join(f"{s[2]*1e3:.0f}meV:{max(abs(s[5]), abs(s[6]))/JUNO:.2f}" for s in rows)
            print(f" {lab:24s} {ordering}  最壞 |Δ|/JUNO 誤差 → {msg}")

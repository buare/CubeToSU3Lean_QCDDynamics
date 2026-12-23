#!/usr/bin/env python3
"""
rg_p1_degenerate.py  (2026-12-23)

接 rg_p1_running.py：把「準簡併情形下 P1 的跑動修正」算完整。
同一套一圈方程與輸入（湯川矩陣 Y_u, Y_d, Y_e、規範耦合、λ、Weinberg 算符 κ 一起跑；
Antusch 等 2001 hep-ph/0108005、2003 hep-ph/0305273、REAP hep-ph/0501272），新增：

  A. 準簡併段延伸到最輕質量 0.3 eV（KATRIN 直接量測上限 m_β < 0.45 eV 以內），
     並用精確一圈解（不是領頭對數近似）檢查 m²/Δm²21 的增強律。
  B. Majorana 相位細掃（α21 每 5°、α31 每 60°），給出每個質量下 Δ 的完整範圍，
     以及 |Δ| 小於 JUNO 誤差 ±0.0016 時 α21 必須落在哪裡。
  C. repo 自己的質量模型 H-TM1min（DYNAMICS_STEP2 §4.5：M_ν = a·1 + b·E23 + c·N，5 個實參數）：
     在 Λ 放這個矩陣，跑到 M_Z 再擬合低能資料。這個模型自己定下 Majorana 相位，
     所以給的是單一曲線，不是範圍。
  D. 誤差預算：y_τ 輸入、Λ、θ23；兩圈只做量級估計（見筆記）。

重點：Y_e 取對角時一圈方程對 κ 逐元素可解，κ(M_Z) = r·J·κ(Λ)·J，J = diag(J_e, J_μ, J_τ)。
rg_p1_running.py 已核對完整矩陣 ODE 和這個式子差 4e-15。所以下面每一點都是「一圈精確」，
準簡併時 m²/Δm² 的大增強也完整算進去，沒有用小量展開。
"""
import sys, os
import numpy as np
from scipy.optimize import least_squares
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rg_p1_running as R

P1, JUNO = R.P1, R.JUNO
DEG = np.pi/180

def hr(s): print("\n" + "="*8 + " " + s, flush=True)

def case(key):
    model, Lam, tb = key
    return R.rescaling(Lam, model, tb)

def lab(key):
    m, L, tb = key
    return f"{m} Λ={L:.0e}" + (f" tanβ={tb}" if tb else "")

# ---------------- H-TM1min（DYNAMICS_STEP2 §4.5）----------------
w = np.exp(2j*np.pi/3)
Uw = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]])/np.sqrt(3)   # 欄 = e, μ, τ（M_l = √3 v U_ω diag(y_e,y_μ,y_τ)）
E23 = np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex)
NN = np.array([[0, 1, -1], [1, 0, 0], [-1, 0, 0]], dtype=complex)

def htm1_flavour(p):
    """回傳帶電輕子質量基底下的 M'（= U* m U†），p = (a, Re b, Im b, Re c, Im c)，單位 eV。"""
    M = p[0]*np.eye(3) + (p[1] + 1j*p[2])*E23 + (p[3] + 1j*p[4])*NN
    return Uw.T @ M @ Uw

def htm1_solve(m1t, s23t, J, r, rng, tries=40):
    def low(p):
        Ml = r*np.diag(J) @ htm1_flavour(p) @ np.diag(J)
        return R.takagi(Ml, "NO")
    def res(p):
        ml, Ul = low(p); q = R.params_from_U(Ul)
        return [(ml[1]**2 - ml[0]**2)/R.DM21 - 1, (ml[2]**2 - ml[0]**2)/R.DM31_NO - 1,
                (q["s13"] - R.S13_TARGET)/1e-4, (q["s23"] - s23t)/1e-3, (ml[0] - m1t)/1e-4]
    sols = []
    for k in range(tries):
        x0 = rng.normal(size=5)*max(m1t, 0.02)
        f = least_squares(res, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
        if f.cost > 1e-14:
            continue
        mh, Uh = R.takagi(htm1_flavour(f.x), "NO")
        if not np.isclose(abs(Uh[0, 0])**2, 2/3, atol=1e-6):   # Λ 處最輕的必須是 TM1 那一行
            continue
        ml, Ul = low(f.x); q = R.params_from_U(Ul)
        sols.append((ml, q))
    return sols

if __name__ == "__main__":
    np.set_printoptions(precision=5, suppress=True)
    keys = [("SM", 2e16, None), ("SM", 1e12, None), ("MSSM", 2e16, 5), ("MSSM", 2e16, 10)]
    RS = {k: case(k) for k in keys}

    hr("0. 一圈精確解的 J（同 rg_p1_running.py 第 1 節）")
    for k in keys:
        _, J, r = RS[k]
        print(f" {lab(k):24s} J_τ/J_e − 1 = {J[2]/J[0]-1:+.3e}   J_μ/J_e − 1 = {J[1]/J[0]-1:+.2e}")

    # ---------------- A ----------------
    hr("A. 標準模型準簡併段（α21 = α31 = 0 最壞情形），延伸到最輕質量 0.3 eV")
    print(" 定義同前：低能 sin²θ13 = 0.02191、sin²θ23 = 0.50、Δm² 擬合到實驗值；Δ = sin²θ12(M_Z) − 0.3184")
    print(" 『Δ/F』：F = |m1 + m2 e^{iα21}|²/Δm²21（低能值）。一圈領頭對數下 Δ ∝ F，所以 Δ/F 應近似為常數。")
    masses = [0.0, 0.02, 0.05, 0.08, 0.1, 0.15, 0.2, 0.3]
    for k in [("SM", 2e16, None), ("SM", 1e12, None)]:
        _, J, r = RS[k]
        for o in ("NO", "IO"):
            print(f"\n -- {lab(k)}，{o}")
            print("  最輕質量   Σm(meV)    sin²θ12(M_Z)   Δ           |Δ|/0.0016   Δ/F")
            for m in masses:
                c = R.solve_case(m, 0.5, +1, 0.0, 0.0, J, r, o)
                if not c["ok"]:
                    print(f"  {m*1e3:6.0f} meV  擬合失敗"); continue
                d = c["low"]["s12"] - P1; ml = c["ml"]
                F = abs(ml[0] + ml[1]*np.exp(1j*c["low"]["a21"]))**2/R.DM21
                print(f"  {m*1e3:6.0f} meV  {ml.sum()*1e3:7.1f}    {c['low']['s12']:.5f}      {d:+.3e}   {abs(d)/JUNO:7.2f}     {d/F:+.3e}")

    # ---------------- B ----------------
    hr("B. Majorana 相位細掃（α21 每 5°、α31 每 60°；相位在 Λ 處給定）")
    print(" 每個質量列出：Δ 的最小、最大；以及 |Δ| ≤ 0.0016 的 α21 範圍（Λ 處的值，對 α31 取最壞）")
    a21s = np.arange(0, 360, 5)*DEG
    a31s = np.arange(0, 360, 60)*DEG
    for k in [("SM", 2e16, None), ("SM", 1e12, None)]:
        _, J, r = RS[k]
        for o in ("NO", "IO"):
            print(f"\n -- {lab(k)}，{o}")
            print("  最輕質量   Δ_min       Δ_max       |Δ|≤JUNO 需要的 α21（Λ 處）")
            for m in [0.0, 0.05, 0.1, 0.2, 0.3]:
                worst = []
                allv = []
                for a21 in a21s:
                    vals = []
                    for a31 in a31s:
                        c = R.solve_case(m, 0.5, +1, a21, a31, J, r, o)
                        if c["ok"]:
                            vals.append(c["low"]["s12"] - P1)
                    vals = np.array(vals)
                    allv += list(vals)
                    worst.append(np.max(np.abs(vals)) if len(vals) else np.inf)
                worst = np.array(worst); allv = np.array(allv)
                okm = worst <= JUNO
                if okm.all():
                    txt = "任何相位都可以"
                elif not okm.any():
                    txt = "沒有相位可以"
                else:
                    ang = a21s[okm]/DEG
                    txt = f"{ang.min():.0f}° 到 {ang.max():.0f}°（共 {okm.sum()} 格 / 72）"
                print(f"  {m*1e3:6.0f} meV  {allv.min():+.2e}   {allv.max():+.2e}   {txt}")

    # ---------------- C ----------------
    hr("C. repo 的質量模型 H-TM1min：M_ν = a·1 + b·E23 + c·N 放在 Λ，跑到 M_Z 再擬合")
    print(" 低能輸入：Δm²21、Δm²31、sin²θ13 = 0.02191、sin²θ23 = 0.50，正常排序；掃 m1。")
    print(" 這個模型自己決定 Majorana 相位，所以每個 m1 只有少數幾支解（列出全部不同的 Δ）。")
    print(" R = sin²θ12 − (1 − 2/(3cos²θ13))，兩者都用 M_Z 的值：這就是拿低能資料檢驗 P1 時的偏差。")
    rng = np.random.default_rng(7)
    # 先核對：J = 1 時 R 必須是 0
    sols0 = htm1_solve(0.02, 0.5, np.ones(3), 1.0, rng, tries=40)
    print(f" 核對（不跑動，J = 1）：找到 {len(sols0)} 個解，max|R| = {max(abs(q['s12']-P1) for _, q in sols0):.1e}")
    for k in keys:
        _, J, r = RS[k]
        print(f"\n -- {lab(k)}")
        print("  m1(meV)  Σm(meV)   α21(低能)   sin²θ12(M_Z)   R           |R|/0.0016")
        for m1 in [0.0132, 0.015, 0.02, 0.03, 0.05, 0.08, 0.1]:
            sols = htm1_solve(m1, 0.5, J, r, rng)
            if not sols:
                print(f"  {m1*1e3:6.1f}   這個 m1 找不到解"); continue
            seen = []
            for ml, q in sols:
                Rv = q["s12"] - (1 - 2/(3*(1 - q["s13"])))
                a21 = (q["a21"]/DEG) % 360
                if any(abs(Rv - s[0]) < 2e-7 for s in seen):
                    continue
                seen.append((Rv, a21, ml, q))
            for Rv, a21, ml, q in sorted(seen, key=lambda s: s[0]):
                print(f"  {m1*1e3:6.1f}   {ml.sum()*1e3:6.1f}    {a21:6.1f}°     {q['s12']:.5f}       {Rv:+.2e}   {abs(Rv)/JUNO:6.3f}")

    # ---------------- D ----------------
    hr("D. 誤差預算（SM，Λ = 2e16，NO，最輕質量 0.1 eV，α21 = 0；Δ 對各輸入的相對變化）")
    _, J0, r0 = RS[("SM", 2e16, None)]
    base = R.solve_case(0.1, 0.5, +1, 0.0, 0.0, J0, r0, "NO")["low"]["s12"] - P1
    print(f" 基準 Δ = {base:+.4e}")
    # y_τ(M_Z) 改 ±2%：Δ 正比於 ∫y_τ²，所以約 ±4%
    old = R.ye0.copy()
    for f in (0.98, 1.02):
        R.ye0 = old*np.array([1, 1, f])
        _, J, r = case(("SM", 2e16, None))
        d = R.solve_case(0.1, 0.5, +1, 0.0, 0.0, J, r, "NO")["low"]["s12"] - P1
        print(f" y_τ(M_Z) × {f}: Δ = {d:+.4e}（{d/base-1:+.1%}）")
    R.ye0 = old
    for L in (1e14, 1e18):
        _, J, r = case(("SM", L, None))
        d = R.solve_case(0.1, 0.5, +1, 0.0, 0.0, J, r, "NO")["low"]["s12"] - P1
        print(f" Λ = {L:.0e}: Δ = {d:+.4e}（{d/base-1:+.1%}）")
    for s23 in (0.45, 0.55):
        d = R.solve_case(0.1, s23, +1, 0.0, 0.0, J0, r0, "NO")["low"]["s12"] - P1
        print(f" sin²θ23 = {s23}: Δ = {d:+.4e}（{d/base-1:+.1%}）")
    print(" 兩圈：κ 的兩圈方程裡和味有關的項是 (Y_e†Y_e)κ 乘上 g²、λ、y_t² 之類再除 16π²，")
    print("       相對一圈約幾個百分比（量級估計，這裡沒有實作）。")

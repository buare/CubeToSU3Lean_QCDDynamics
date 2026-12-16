"""五行定向 → 輕子 CP 相位的正負號（立體易，第二版規則 + 規則 W）
世代空間的基底 = 外卦三條爻的軸：0 = 二爻（外卦初位）、1 = 四爻（外卦中位）、2 = 上爻（外卦上位）。
"""
import numpy as np, itertools
from scipy.linalg import logm
np.set_printoptions(precision=5, suppress=True)

# --- 1. 五行在外卦上的方向（一陽卦：震=陽在初位，坎=中位，艮=上位） ---
WX = {'震':0,'坎':4,'艮':2}          # 木0 火1 土2 金3 水4
pos = {'震':0,'坎':1,'艮':2}
W = np.zeros((3,3))
for a,b in itertools.permutations(WX,2):
    if (WX[b]-WX[a])%5 in (1,2):     # a 生 b 或 a 剋 b：陽從 a 的位置搬到 b 的位置
        W[pos[b],pos[a]] = 1
print("W (五行定向在三條軸上) =\n", W)
assert np.allclose(W@W.T, np.eye(3)) and np.allclose(np.linalg.matrix_power(W,3), np.eye(3))
# 二陽層（巽離兌）讀出的要相同
WX2 = {'巽':0,'離':1,'兌':3}; hole = {'巽':0,'離':1,'兌':2}  # 巽=初位陰(陽在中上)…以「陰」的位置記
# 二陽卦 a→b：陽從 a 有、b 沒有的軸搬到 b 有、a 沒有的軸；兩者的陰位置分別是 hole[a]、hole[b]
W2 = np.zeros((3,3))
for a,b in itertools.permutations(WX2,2):
    if (WX2[b]-WX2[a])%5 in (1,2):
        W2[hole[a],hole[b]] = 1          # 陽搬到 a 原本陰的位置，來自 b 的陰位置
assert np.allclose(W2, W), W2
print("二陽層讀出相同 ✓")

# --- 2. 五行轉動的生成元（標準量子力學慣例 W = exp(-i·(2π/3)·J)） ---
th = 2*np.pi/3
J = 1j*logm(W)/th
J = (J+J.conj().T)/2
ev, V = np.linalg.eigh(J)
print("J 的本徵值:", ev.round(6))
f = {int(round(e)): V[:,k] for k,e in enumerate(ev)}
f0 = f[0]*np.sign(f[0].sum().real)
assert np.allclose(np.abs(f0), 1/np.sqrt(3))

# --- 3. 帶電輕子：√M 對 P 不變 → 本徵向量 f0, f+, f- ---
me, mmu, mtau = 0.51099895, 105.6583755, 1776.93
# 規則 W：√M 的轉動部分順著五行方向，即 J 的係數 κ > 0
# TM1 + 微中子部門為實數 ⇒ e 必須是 f0（見 §3 的檢查）；κ>0 ⇒ 較重的 τ 落在 J=+1
def U_e_for(kappa_sign):
    fp, fm = (f[1], f[-1]) if kappa_sign > 0 else (f[-1], f[1])
    return np.column_stack([f0, fm, fp])   # 欄 = e, μ, τ
Ue = U_e_for(+1)
r = np.sqrt([me, mmu, mtau])
Phi = Ue @ np.diag(r) @ Ue.conj().T
kappa = np.trace(Phi@J).real/np.trace(J@J).real
print("√M 在 J 上的係數 κ =", round(kappa,4), "(>0 ✓)")
assert kappa > 0 and np.allclose(Phi@W, W@Phi)
Q = (r**2).sum()/r.sum()**2; print("Koide Q =", round(Q,6))

# --- 4. 微中子：XT 的像 = 法向量 n1 的鏡射，n1·(1,1,1) = √2 ⇒ n1 = (1,1,0)/√2 類 ---
def pmns(n1, theta, Ue):
    n1 = n1/np.linalg.norm(n1)
    a = np.cross(n1, np.ones(3)); a/=np.linalg.norm(a)
    b = np.cross(n1, a)
    nu2 = np.cos(theta)*a + np.sin(theta)*b
    nu3 = -np.sin(theta)*a + np.cos(theta)*b
    O = np.column_stack([n1, nu2, nu3])            # 實正交：微中子部門不帶虛數
    return Ue.conj().T @ O
def params(U):
    s13 = abs(U[0,2]); c13 = np.sqrt(1-s13**2)
    s12 = abs(U[0,1])/c13; s23 = abs(U[1,2])/c13
    Jcp = np.imag(U[0,0]*U[1,1]*np.conj(U[0,1])*np.conj(U[1,0]))
    c12,c23 = np.sqrt(1-s12**2), np.sqrt(1-s23**2)
    sind = Jcp/(s12*c12*s23*c23*s13*c13**2)
    return s12**2, s23**2, s13**2, Jcp, sind
s13sq = 0.02195
print("\n|U_e1|², |U_μ1|², |U_τ1|² 與 θ13, θ12, θ23, J, sin δ：")
results = []
for n1 in [np.array(v,float) for v in [(1,1,0),(0,1,1),(1,0,1)]]:
    from scipy.optimize import brentq
    g = lambda t: params(pmns(n1,t,Ue))[2]-s13sq
    ts = np.linspace(-np.pi/2, np.pi/2, 2001); vals=[g(t) for t in ts]
    roots=[brentq(g,ts[i],ts[i+1]) for i in range(len(ts)-1) if vals[i]*vals[i+1]<0]
    for t in roots:
        U = pmns(n1,t,Ue); s12,s23,s13,Jc,sd = params(U)
        col1 = np.abs(U[:,0])**2
        results.append(sd)
        print(f"n1={n1.astype(int)} θ={t:+.4f}  |U·1|²={col1.round(4)}  s12²={s12:.4f} s23²={s23:.4f} J={Jc:+.5f} sinδ={sd:+.4f}")
        assert np.allclose(col1,[2/3,1/6,1/6])
print("\n所有解的 sin δ 正負號:", sorted(set(np.sign(np.round(results,6)))))

# --- 5. 對照：把規則 W 反過來（κ<0），或不用 e=f0 ---
Ur = U_e_for(-1)
U = pmns(np.array([1.,1,0]), 0.1, Ur); print("κ<0 時 sinδ =", round(params(U)[4],4))
# e 放在複數模式時 TM1 的第一欄做不出來
for ecol in (f[1], f[-1]):
    best = max(abs(np.vdot(ecol, v/np.linalg.norm(v)))**2 for v in np.random.default_rng(0).normal(size=(20000,3)))
    print("e 若是複數模式，實向量能給的 |U_e1|² 最大 =", round(best,4), "(< 2/3)")

# --- 6. 正負號由兩個獨立位元相乘：五行（帶電輕子）× 微中子 2–3 平面裡的轉向 ---
print("\n符號表（列 = 五行方向 κ 的正負，欄 = 微中子轉角 θ 的正負）：")
for ks in (+1,-1):
    row=[]
    for ts in (+1,-1):
        row.append(np.sign(params(pmns(np.array([1.,1,0]), ts*1.3113, U_e_for(ks)))[4]))
    print(f"κ{'>' if ks>0 else '<'}0 :", row)
# 改用別的軸標號（奇置換）不改變物理：Ue→S·Ue、O→S·O
S = np.eye(3)[[1,0,2]]
U1 = pmns(np.array([1.,1,0]), 1.3113, Ue)
n1 = np.array([1.,1,0])/np.sqrt(2)
a = np.cross(n1,np.ones(3)); a/=np.linalg.norm(a); b=np.cross(n1,a)
O = np.column_stack([n1, np.cos(1.3113)*a+np.sin(1.3113)*b, -np.sin(1.3113)*a+np.cos(1.3113)*b])
U2 = (S@Ue).conj().T @ (S@O)
assert np.allclose(U1,U2); print("換軸標號不變 ✓")

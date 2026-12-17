import CubeToSU3.Core

/-!
# RGBridge：從 Core 的八個矩陣到一圈跑動的 1/y 線性律

只用 Lean 核心（無 Mathlib），全在 ℤ 上。證明只用 `decide`、`simp`、`omega`。

## 這條鏈

1. 伴隨 Casimir：Killing 形式 = 6 × 跡形式，即 C_A / T_F = 6（`killing_eq_six_trace`）
2. 基本 Casimir：對跡形式的對偶基求和 = (8/3)·I，即 C_F / T_F = 8/3（`casimir_fund`）
3. 兩者相除：C_A / C_F = 9/4（`CA_over_CF`），與講義表 3-2 的 2.25 一致
4. 取慣例 T_F = 1/2：C_A = 3，於是 3β₀ = 33 − 2 n_f（`beta0Times3_formula`）
5. 漸近自由 ⟺ n_f ≤ 16（`asymptotic_freedom_iff`）
6. dy/dx = −k y² 在射影座標下是 2×2 冪零生成元 N（N² = 0）的流，
   故 e^{xN} = I + xN 恰好截斷，1/y 對 x 嚴格線性（`shear_*`）；
   對照 ODE 甲的 D² = −3I（Core 的 `D_squared_on_zero_sum`）給出振盪。

## 誠實的邊界

* 係數 11/3 與 4/3 來自場論一圈圖計算，**不是**立方體定理；本檔把它們當輸入。
* T_F = 1/2 是正規化慣例；不依賴慣例的只有比值 C_A/T_F、C_F/T_F、C_A/C_F。
* 流參數 c = (β₀/2π)·ln(Q/M_Z) 是實數；這裡只證其整數骨架（群律、截斷、極點）。
-/

namespace CubeToSU3
namespace RGBridge

/-! ## 1. 基底、座標與伴隨作用 -/

/-- Core 的八個座標方向，順序與 `reconstruct` 一致。 -/
def basis : List Mat3 := [H01, H12, E01, E02, E10, E12, E20, E21]

/-- 無跡矩陣在上述基底下的八個座標（見 Core 的 `traceless_coordinate_formula`）。 -/
def coords (A : Mat3) : List Int :=
  [A.a00, -A.a22, A.a01, A.a02, A.a10, A.a12, A.a20, A.a21]

theorem basis_length : basis.length = 8 := by decide

/-- 座標讀回自己：第 i 個基底向量的座標是第 i 個單位向量。 -/
theorem coords_basis :
    basis.map coords =
      [[1,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0], [0,0,1,0,0,0,0,0], [0,0,0,1,0,0,0,0],
       [0,0,0,0,1,0,0,0], [0,0,0,0,0,1,0,0], [0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,1]] := by
  decide

/-- 列表第 i 項，越界取 0。 -/
def nth (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Killing 形式 K(X,Y) = tr(ad X ∘ ad Y)，對八個基底向量逐一取對角元求和。 -/
def killing (X Y : Mat3) : Int :=
  ((List.range 8).zip basis).foldl
    (fun acc (p : Nat × Mat3) =>
      acc + nth (coords (Mat3.commutator X (Mat3.commutator Y p.2))) p.1) 0

/-- 跡形式 tr(XY)。 -/
def traceForm (X Y : Mat3) : Int := Mat3.trace (Mat3.mul X Y)

/-! ## 2. 伴隨 Casimir：C_A / T_F = 6 -/

/-- 所有 64 對基底向量上，Killing 形式恰為跡形式的 6 倍（= 2N，N = 3）。
兩者都是雙線性的，故在整個無跡代數上成立。 -/
theorem killing_eq_six_trace :
    basis.all (fun X => basis.all (fun Y => killing X Y == 6 * traceForm X Y)) = true := by
  decide

/-- 從 Core 的矩陣直接讀出的比值 C_A / T_F。 -/
def CA_over_TF : Int := killing E01 E10 / traceForm E01 E10

theorem CA_over_TF_eq : CA_over_TF = 6 := by decide

/-! ## 3. 基本 Casimir：C_F / T_F = 8/3 -/

/-- 跡形式的 Gram 矩陣：E_ij 與 E_ji 配對為 1；Cartan 部分為 [[2,−1],[−1,2]]。 -/
theorem trace_gram :
    traceForm E01 E10 = 1 ∧ traceForm E02 E20 = 1 ∧ traceForm E12 E21 = 1 ∧
    traceForm H01 H01 = 2 ∧ traceForm H01 H12 = -1 ∧ traceForm H12 H12 = 2 := by
  decide

/-- 基本表示的 Casimir 乘 3（Cartan 部分用逆 Gram 矩陣 (1/3)[[2,1],[1,2]]）：
3·Σ_{i≠j} E_ij E_ji + (2H01² + H01H12 + H12H01 + 2H12²)。 -/
def casimirFundTimes3 : Mat3 :=
  Mat3.add
    (Mat3.smul 3 (Mat3.sum [Mat3.mul E01 E10, Mat3.mul E10 E01,
                            Mat3.mul E02 E20, Mat3.mul E20 E02,
                            Mat3.mul E12 E21, Mat3.mul E21 E12]))
    (Mat3.sum [Mat3.smul 2 (Mat3.mul H01 H01), Mat3.mul H01 H12,
               Mat3.mul H12 H01, Mat3.smul 2 (Mat3.mul H12 H12)])

/-- 3·C_F/T_F · I = 8·I：基本 Casimir 是純量 8/3（Schur 引理的具體實例）。 -/
theorem casimir_fund : casimirFundTimes3 = Mat3.smul 8 I3 := by decide

/-- 從 Core 讀出的 3·C_F/T_F。 -/
def CF_over_TF_times3 : Int := casimirFundTimes3.a00

theorem CF_over_TF_times3_eq : CF_over_TF_times3 = 8 := by decide

/-- C_A / C_F = 6 / (8/3) = 9/4，寫成整數交叉相乘：4·(C_A/T_F)·3 = 9·(3C_F/T_F)。 -/
theorem CA_over_CF : 4 * (CA_over_TF * 3) = 9 * CF_over_TF_times3 := by decide

/-- 跡的一致性：對偶基求和 Σ_a X_a X^a 的跡等於伴隨維數 d_A = 8
（兩邊乘 3 後為 24 = 3 × 8），即 d_F · C_F = d_A · T_F 的整數形式。 -/
theorem casimir_trace_consistency :
    Mat3.trace casimirFundTimes3 = 3 * (basis.length : Int) := by decide

/-! ## 4. β₀（慣例 T_F = 1/2） -/

/-- C_A = (C_A/T_F)·T_F = 6 · 1/2 = 3。 -/
def CA : Int := CA_over_TF / 2

theorem CA_eq : CA = 3 := by decide
theorem CA_over_TF_even : CA_over_TF % 2 = 0 := by decide

/-- 3β₀ = 11·C_A − 4·T_F·n_f = 11·C_A − 2·n_f。
（11/3 與 4/3 為場論一圈輸入；C_A 由上面從 Core 算出。） -/
def beta0Times3 (nf : Nat) : Int := 11 * CA - 2 * (nf : Int)

theorem beta0Times3_formula (nf : Nat) : beta0Times3 nf = 33 - 2 * (nf : Int) := by
  unfold beta0Times3; rw [CA_eq]; omega

/-- 常用的味數：n_f = 3,4,5,6 時 β₀ = 9, 25/3, 23/3, 7。 -/
theorem beta0_table :
    beta0Times3 3 = 27 ∧ beta0Times3 4 = 25 ∧ beta0Times3 5 = 23 ∧ beta0Times3 6 = 21 := by
  decide

/-- 漸近自由（β₀ > 0）恰好在 n_f ≤ 16 時成立。 -/
theorem asymptotic_freedom_iff (nf : Nat) : 0 < beta0Times3 nf ↔ nf ≤ 16 := by
  rw [beta0Times3_formula]
  constructor <;> intro h <;> omega

/-- 對照：若群換成 SU(N)（C_A/T_F = 2N），3β₀ = 11N − 2n_f。
同樣 n_f = 5，SU(2)、SU(3)、SU(4) 給出不同斜率，而 SU(3) 那一格等於上面從 Core 算出的值。 -/
def beta0Times3_SUN (N nf : Nat) : Int := 11 * (N : Int) - 2 * (nf : Int)

theorem beta0_distinguishes_N :
    beta0Times3_SUN 2 5 = 12 ∧ beta0Times3_SUN 3 5 = 23 ∧ beta0Times3_SUN 4 5 = 34 ∧
    beta0Times3_SUN 3 5 = beta0Times3 5 := by
  decide

/-! ## 5. 1/y 線性律：射影座標下的冪零流 -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2

def mul (M K : Mat2) : Mat2 :=
  ⟨M.a * K.a + M.b * K.c, M.a * K.b + M.b * K.d,
   M.c * K.a + M.d * K.c, M.c * K.b + M.d * K.d⟩

def add (M K : Mat2) : Mat2 := ⟨M.a + K.a, M.b + K.b, M.c + K.c, M.d + K.d⟩
def smul (s : Int) (M : Mat2) : Mat2 := ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩

/-- 作用在射影座標 (p, q) 上，代表 y = p / q。 -/
def act (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

end Mat2

def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def zero2 : Mat2 := ⟨0, 0, 0, 0⟩

/-- 一圈跑動的生成元：N = [[0,0],[1,0]]。 -/
def N : Mat2 := ⟨0, 0, 1, 0⟩

/-- 流參數 c 的剪切 [[1,0],[c,1]]，物理上 c = (β₀/2π)·ln(Q/M_Z)。 -/
def shear (c : Int) : Mat2 := ⟨1, 0, c, 1⟩

/-- 冪零：N² = 0。對照 ODE 甲的 D² = −3I（振盪），這裡的平方為零（剪切）。 -/
theorem N_sq_zero : Mat2.mul N N = zero2 := by decide

/-- 指數級數在第一項截斷：e^{cN} = I + cN，沒有任何高次項。 -/
theorem shear_eq_exp (c : Int) : shear c = Mat2.add I2 (Mat2.smul c N) := by
  simp [shear, Mat2.add, Mat2.smul, I2, N]

/-- 群律：先跑 a 再跑 b 等於一次跑 a + b（重整化群的「群」）。 -/
theorem shear_add (a b : Int) : Mat2.mul (shear b) (shear a) = shear (a + b) := by
  simp only [Mat2.mul, shear, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem shear_zero : shear 0 = I2 := by decide

theorem shear_inverse (c : Int) : Mat2.mul (shear (-c)) (shear c) = I2 := by
  simp only [Mat2.mul, shear, I2, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- 1/y 線性律：y = p/q 經流參數 c 之後，1/y 的射影形式 q/p 恰好加 c。
(p, q) ↦ (p, q + c·p)，即 1/y' = 1/y + c。 -/
theorem shear_inverse_linear (c p q : Int) :
    Mat2.act (shear c) (p, q) = (p, q + c * p) := by
  simp only [Mat2.act, shear]
  refine Prod.ext ?_ ?_ <;> simp <;> omega

/-- 等差性：沿等間距流參數取樣，1/y 的射影分量形成等差數列。 -/
theorem shear_arithmetic (c p q : Int) (n : Nat) :
    (Mat2.act (shear (n * c)) (p, q)).2 = q + (n : Int) * c * p := by
  simp only [Mat2.act, shear]
  simp [Int.mul_assoc]
  omega

/-- 極點（Λ）：y' 發散恰好在 q + c·p = 0，也就是 1/y' = 0。
非線性方程在有限流參數處生出一個尺度，這就是維度嬗變的整數骨架。 -/
theorem landau_pole (c p q : Int) :
    (Mat2.act (shear c) (p, q)).2 = 0 ↔ q + c * p = 0 := by
  simp only [Mat2.act, shear]
  constructor <;> intro h <;> omega

/-- 沒有跑動 ⟺ 流是恆等：c = 0 時 y 不變。 -/
theorem no_running_iff (c : Int) : shear c = I2 ↔ c = 0 := by
  simp [shear, I2]

end RGBridge
end CubeToSU3

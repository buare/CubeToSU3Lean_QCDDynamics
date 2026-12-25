/-!
# 八卦立方體與介子九重態的六個對應

只用 Lean 核心，不需要 Mathlib，可以單獨編譯（Lean 4.16.0）。全部用 `decide`，沒有 sorry。
這是權圖位置的形式對應，不是物理主張，也推不出介子的質量。

## 約定
- 三爻卦是 `Fin 8`：bit2 = 初爻、bit1 = 二爻、bit0 = 三爻（和 `DaguaCube`、`FlyingStar` 相同）。
  坤 0、艮 1、坎 2、巽 3、震 4、離 5、兌 6、乾 7。陽爻 +1、陰爻 −1。
- P 是三爻輪換，(P v) i = v (i + 1)；D = P − P²。
- 味：0 = u、1 = d、2 = s。初、二、三爻配 u、d、s 是一種選法；六種選法都成立（`any_labels`）。
- 介子 q q̄′ 的權是 e_q − e_q′。洛書數取除以 9 的餘數，9 記作 0。
-/

set_option maxRecDepth 20000

namespace CubeToSU3.MesonNonet

/-! ## 1. 立方體頂點與 D = P − P² -/

/-- 第 i 爻的座標：陽 +1、陰 −1（i = 0 初、1 二、2 三） -/
def vtx (v : Fin 8) (i : Fin 3) : Int := if v.val / 2 ^ (2 - i.val) % 2 = 1 then 1 else -1

/-- 三爻輪換 -/
def P (x : Fin 3 → Int) : Fin 3 → Int := fun i => x (i + 1)
/-- D = P − P² -/
def D (x : Fin 3 → Int) : Fin 3 → Int := fun i => P x i - P (P x) i

/-- 錯卦：三爻全變 -/
def cuo (v : Fin 8) : Fin 8 := ⟨7 - v.val, by omega⟩
theorem cuo_vtx : ∀ v i, vtx (cuo v) i = - vtx v i := by decide

/-- 先天卦配洛書數（乾 9 記作 0） -/
def N : Fin 8 → Fin 9
  | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 2 | 4 => 8 | 5 => 3 | 6 => 4 | 7 => 0
/-- 錯卦就是合十 -/
theorem cuo_heshi : ∀ v, N (cuo v) = 10 - N v := by decide

/-! ## 2. 介子的權 -/

/-- 味道的座標 e_q -/
def e (q : Fin 3) (i : Fin 3) : Int := if i = q then 1 else 0
/-- 介子 q q̄′ 的權 -/
def wt (m : Fin 3 × Fin 3) (i : Fin 3) : Int := e m.1 i - e m.2 i
/-- 反粒子：夸克和反夸克對調 -/
def anti (m : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (m.2, m.1)
theorem anti_wt : ∀ a b i, wt (anti (a, b)) i = - wt (a, b) i := by decide

/-- 電荷的 3 倍（u = 2、d = s = −1）、同位旋 I₃ 的 2 倍、奇異數 S（s = −1） -/
def Q3 (q : Fin 3) : Int := if q = 0 then 2 else -1
def I2 (q : Fin 3) : Int := if q = 0 then 1 else if q = 1 then -1 else 0
def Sq (q : Fin 3) : Int := if q = 2 then -1 else 0
/-- (3Q, 2I₃, S) -/
def charges (m : Fin 3 × Fin 3) : Int × Int × Int :=
  (Q3 m.1 - Q3 m.2, I2 m.1 - I2 m.2, Sq m.1 - Sq m.2)

def Kp : Fin 3 × Fin 3 := (0, 2)      -- K⁺ = u s̄
def K0 : Fin 3 × Fin 3 := (1, 2)      -- K⁰ = d s̄
def pip : Fin 3 × Fin 3 := (0, 1)     -- π⁺ = u d̄
def pim : Fin 3 × Fin 3 := (1, 0)     -- π⁻ = d ū
def Km : Fin 3 × Fin 3 := (2, 0)      -- K⁻ = s ū
def K0bar : Fin 3 × Fin 3 := (2, 1)   -- K̄⁰ = s d̄

/-- 六個介子的 (3Q, 2I₃, S) 都是標準值 -/
theorem charges_ok :
    charges Kp = (3, 1, 1) ∧ charges K0 = (0, -1, 1) ∧ charges pip = (3, 2, 0) ∧
    charges pim = (-3, -2, 0) ∧ charges Km = (-3, -1, -1) ∧ charges K0bar = (0, 1, -1) := by
  decide

/-! ## 3. 六個對應 -/

/-- 對照表；乾、坤沒有對應 -/
def meson : Fin 8 → Option (Fin 3 × Fin 3)
  | 6 => some pip | 1 => some pim      -- 兌 4、艮 6
  | 2 => some Kp  | 5 => some Km       -- 坎 7、離 3
  | 3 => some K0  | 4 => some K0bar    -- 巽 2、震 8
  | _ => none

/-- **六個對應**：D 作用在卦的頂點上，恰好是該介子的權的兩倍 -/
theorem six :
    (∀ i, D (vtx 6) i = 2 * wt pip i) ∧ (∀ i, D (vtx 1) i = 2 * wt pim i) ∧
    (∀ i, D (vtx 2) i = 2 * wt Kp i) ∧ (∀ i, D (vtx 5) i = 2 * wt Km i) ∧
    (∀ i, D (vtx 3) i = 2 * wt K0 i) ∧ (∀ i, D (vtx 4) i = 2 * wt K0bar i) := by decide

/-- 這張表不是挑出來的：D v = 2·wt(q, q′) 而 q ≠ q′，恰好就是表上的配對 -/
theorem table_forced : ∀ (v : Fin 8) (a b : Fin 3), a ≠ b →
    ((∀ i, D (vtx v) i = 2 * wt (a, b) i) ↔ meson v = some (a, b)) := by decide +kernel

/-- 只有坤、乾被 D 送到 0 -/
theorem center_iff : ∀ v, (∀ i, D (vtx v) i = 0) ↔ v = 0 ∨ v = 7 := by decide
/-- 所以 D 分不出坤和乾，也分不出中間的 uū、dd̄、ss̄ -/
theorem center_blind : (∀ i, D (vtx 0) i = D (vtx 7) i) ∧ ∀ a i, wt (a, a) i = 0 := by decide

/-- 從介子反查卦 -/
def gua (m : Fin 3 × Fin 3) : Fin 8 :=
  if m = pip then 6 else if m = pim then 1 else if m = Kp then 2 else
  if m = Km then 5 else if m = K0 then 3 else 4
/-- 一對一，而且六個都用到 -/
theorem bijective : (∀ a b : Fin 3, a ≠ b → meson (gua (a, b)) = some (a, b)) ∧
    (∀ v : Fin 8, v ≠ 0 → v ≠ 7 → (meson v).map gua = some v) := by decide

/-- **合十（錯卦）就是粒子換成反粒子** -/
theorem heshi_is_anti : ∀ v, meson (cuo v) = (meson v).map anti := by decide
/-- 三對洛書數：4-6 是 π⁺π⁻、7-3 是 K⁺K⁻、2-8 是 K⁰K̄⁰ -/
theorem three_pairs :
    (N 6, N 1, meson 6, meson 1) = (4, 6, some pip, some pim) ∧
    (N 2, N 5, meson 2, meson 5) = (7, 3, some Kp, some Km) ∧
    (N 3, N 4, meson 3, meson 4) = (2, 8, some K0, some K0bar) := ⟨rfl, rfl, rfl⟩

/-! ## 4. 換一種爻與味的配法 -/

/-- 三爻配三味的全部六種配法 -/
def lab : Fin 6 → Fin 3 → Fin 3
  | 0, i => i | 1, i => i + 1 | 2, i => i + 2 | 3, i => 0 - i | 4, i => 1 - i | 5, i => 2 - i
theorem lab_all : (∀ k, ∀ i j, lab k i = lab k j → i = j) ∧
    (∀ k l, (∀ i, lab k i = lab l i) → k = l) ∧
    (∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ¬ ∀ k, ¬ (lab k 0 = a ∧ lab k 1 = b ∧ lab k 2 = c)) := by decide +kernel

/-- 第 k 種配法下的對照 -/
def mesonL (k : Fin 6) (v : Fin 8) : Option (Fin 3 × Fin 3) :=
  (meson v).map fun m => (lab k m.1, lab k m.2)
/-- 任何配法下：權仍是 D v 的一半（座標跟著改名）、合十仍是反粒子、六卦仍各得不同的介子 -/
theorem any_labels : ∀ k v,
    (∀ a b, meson v = some (a, b) →
      ∀ i, D (vtx v) i = 2 * wt (lab k a, lab k b) (lab k i)) ∧
    mesonL k (cuo v) = (mesonL k v).map anti ∧
    (∀ w, v ≠ 0 → v ≠ 7 → mesonL k v = mesonL k w → v = w) := by decide +kernel

/-! ## 5. 對不上的地方 -/

/-- 中間三個（坤 1、中宮 5、乾 9）裡，合十對調 1 和 9；介子 qq̄ 的反粒子卻都是自己 -/
theorem center_mismatch : (10 - 1 : Fin 9) = 0 ∧ (10 - 5 : Fin 9) = 5 ∧ (1 : Fin 9) ≠ 0 ∧
    ∀ a, anti (a, a) = (a, a) := by decide

/-- 外圈六個洛書數 -/
def outer (x : Fin 9) : Bool := x != 0 && x != 1 && x != 5
/-- 飛法 x ↦ x + c 或 c − x 之中，保持外圈的只有「不動」和「合十」 -/
theorem flight_keeps_outer :
    (∀ c, (∀ x, outer (x + c) = outer x) ↔ c = 0) ∧
    (∀ c, (∀ x, outer (c - x) = outer x) ↔ c = 10) := by decide

end CubeToSU3.MesonNonet

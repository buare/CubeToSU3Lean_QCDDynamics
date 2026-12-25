/-!
# 九格環與三格環的能階重合

只用 Lean 核心，不需要 Mathlib，可以單獨編譯（Lean 4.16.0），沒有 sorry。
這是數學上的形式對應，不是對飛星的物理主張。

## 約定
- 九格環的位置是 `Fin 9`，三格環是 `Fin 3`，都用餘數相加；9 記作 0。
- 走一格：(S f) x = f (x + 1)。三格環上它就是 P，(P f) i = f (i + 1)，P² = P⁻¹。
- `sumOp` 是兩個方向相加（P + P²），`difOp` 是兩個方向相減（D = P − P²）。
- H = i·D 只差一個常數 i，所以本檔直接處理 D；D 的本徵值 μ 對應 H 的能階 i·μ。

## 主要定理
- `sum_lift`、`dif_lift`：三格環的每一個本徵態，拉到九格環後本徵值不變（任何數系都成立）
- `nine_waves_sum`、`nine_waves_dif`、`complete`：九個波就是九格環的全部本徵態
- `coincide_sum`、`coincide_dif`：重合的恰好是 m = 0、3、6（6 就是 −3）
- `others_vanish`：其餘六個波壓成三組後變成 0
-/

set_option maxRecDepth 20000

namespace CubeToSU3.RingNine

/-! ## 1. 任何數系都成立的部分 -/

/-- 星數屬於哪一組：除以 3 的餘數（1 = 147、2 = 258、0 = 369） -/
def cls (x : Fin 9) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
theorem cls_succ : ∀ x, cls (x + 1) = cls x + 1 := by decide
theorem cls_pred : ∀ x, cls (x - 1) = cls x - 1 := by decide
/-- 每一組的代表 -/
def rep (i : Fin 3) : Fin 9 := ⟨i.val, by omega⟩
theorem cls_rep : ∀ i, cls (rep i) = i := by decide

section general
variable {R : Type}

/-- 三格環上的函數拉到九格環：同組的三格取同一個值 -/
def lift (g : Fin 3 → R) : Fin 9 → R := fun x => g (cls x)

/-- 兩個方向相加、相減 -/
def sumOp {n : Nat} [NeZero n] [Add R] (f : Fin n → R) : Fin n → R := fun x => f (x + 1) + f (x - 1)
def difOp {n : Nat} [NeZero n] [Sub R] (f : Fin n → R) : Fin n → R := fun x => f (x + 1) - f (x - 1)

/-- 三格環上退一格就是 P 做兩次，所以 difOp 就是 D = P − P² -/
theorem pred_eq_two : ∀ i : Fin 3, i - 1 = i + 1 + 1 := by decide

/-- 先拉再走，等於先走再拉：順飛一步壓成三組就是 P -/
theorem shift_lift (g : Fin 3 → R) (x : Fin 9) :
    lift g (x + 1) = lift (fun i => g (i + 1)) x := by simp only [lift, cls_succ]

theorem sumOp_lift [Add R] (g : Fin 3 → R) (x : Fin 9) :
    sumOp (lift g) x = lift (sumOp g) x := by simp only [sumOp, lift, cls_succ, cls_pred]
theorem difOp_lift [Sub R] (g : Fin 3 → R) (x : Fin 9) :
    difOp (lift g) x = lift (difOp g) x := by simp only [difOp, lift, cls_succ, cls_pred]

/-- **重合（相加）**：g 是三格環上本徵值 e 的態 ⇔ 拉到九格環後是本徵值 e 的態 -/
theorem sum_lift [Add R] [Mul R] (e : R) (g : Fin 3 → R) :
    (∀ i, sumOp g i = e * g i) ↔ ∀ x, sumOp (lift g) x = e * lift g x := by
  constructor
  · intro h x; rw [sumOp_lift]; exact h (cls x)
  · intro h i; have := h (rep i); rw [sumOp_lift] at this; simpa only [lift, cls_rep] using this
/-- **重合（相減）**：D 的本徵態同樣原封不動地進到九格環 -/
theorem dif_lift [Sub R] [Mul R] (e : R) (g : Fin 3 → R) :
    (∀ i, difOp g i = e * g i) ↔ ∀ x, difOp (lift g) x = e * lift g x := by
  constructor
  · intro h x; rw [difOp_lift]; exact h (cls x)
  · intro h i; have := h (rep i); rw [difOp_lift] at this; simpa only [lift, cls_rep] using this

/-- 不同的態拉上去仍然不同 -/
theorem lift_injective (g h : Fin 3 → R) (e : ∀ x, lift g x = lift h x) : ∀ i, g i = h i := by
  intro i; have := e (rep i); simpa only [lift, cls_rep] using this
/-- 拉上去的態，恰好是每三格重複一次的態 -/
theorem lift_iff_period (f : Fin 9 → R) :
    (∀ x, f (x + 3) = f x) ↔ ∃ g : Fin 3 → R, ∀ x, f x = lift g x := by
  constructor
  · intro h
    refine ⟨fun i => f (rep i), fun x => ?_⟩
    show f x = f (rep (cls x))
    exact (match x with
      | 0 => rfl | 1 => rfl | 2 => rfl
      | 3 => h 0 | 4 => h 1 | 5 => h 2
      | 6 => (h 3).trans (h 0) | 7 => (h 4).trans (h 1) | 8 => (h 5).trans (h 2))
  · intro ⟨g, hg⟩ x
    have c : ∀ x, cls (x + 3) = cls x := by decide
    rw [hg, hg, lift, lift, c]

/-- 合十 x ↦ 10 − x -/
def refl (f : Fin 9 → R) : Fin 9 → R := fun x => f (10 - x)
theorem ten_sub : ∀ x : Fin 9, 10 - (x + 1) = 10 - x - 1 ∧ 10 - (x - 1) = 10 - x + 1 := by decide
/-- 合十把兩個方向對調：相減時順序顛倒（D 變成 −D），相加時只是交換兩項 -/
theorem refl_swaps [Sub R] [Add R] (f : Fin 9 → R) (x : Fin 9) :
    difOp (refl f) x = f (10 - x - 1) - f (10 - x + 1) ∧
    sumOp (refl f) x = f (10 - x - 1) + f (10 - x + 1) := by
  simp only [difOp, sumOp, refl, (ten_sub x).1, (ten_sub x).2, and_self]
end general

/-- 用整數寫：D(合十 f) = −合十(D f)，而相加的算子和合十可交換 -/
theorem refl_neg (f : Fin 9 → Int) (x : Fin 9) :
    difOp (refl f) x = - refl (difOp f) x ∧ sumOp (refl f) x = refl (sumOp f) x := by
  rw [(refl_swaps f x).1, (refl_swaps f x).2]
  simp only [refl, difOp, sumOp]
  omega

/-! ## 2. 分圓整數 ℤ[ζ]，ζ 是九次單位根：ζ⁶ + ζ³ + 1 = 0 -/

/-- a0 + a1 ζ + … + a5 ζ⁵ -/
structure Z9 where
  (a0 a1 a2 a3 a4 a5 : Int)
  deriving DecidableEq

namespace Z9
def ofInt (n : Int) : Z9 := ⟨n, 0, 0, 0, 0, 0⟩
instance : Add Z9 := ⟨fun x y => ⟨x.a0+y.a0, x.a1+y.a1, x.a2+y.a2, x.a3+y.a3, x.a4+y.a4, x.a5+y.a5⟩⟩
instance : Sub Z9 := ⟨fun x y => ⟨x.a0-y.a0, x.a1-y.a1, x.a2-y.a2, x.a3-y.a3, x.a4-y.a4, x.a5-y.a5⟩⟩
/-- 乘開後用 ζ⁶ = −ζ³ − 1、ζ⁷ = −ζ⁴ − ζ、ζ⁸ = −ζ⁵ − ζ²、ζ⁹ = 1、ζ¹⁰ = ζ 化簡 -/
instance : Mul Z9 := ⟨fun x y =>
  let c0 := x.a0*y.a0
  let c1 := x.a0*y.a1 + x.a1*y.a0
  let c2 := x.a0*y.a2 + x.a1*y.a1 + x.a2*y.a0
  let c3 := x.a0*y.a3 + x.a1*y.a2 + x.a2*y.a1 + x.a3*y.a0
  let c4 := x.a0*y.a4 + x.a1*y.a3 + x.a2*y.a2 + x.a3*y.a1 + x.a4*y.a0
  let c5 := x.a0*y.a5 + x.a1*y.a4 + x.a2*y.a3 + x.a3*y.a2 + x.a4*y.a1 + x.a5*y.a0
  let c6 := x.a1*y.a5 + x.a2*y.a4 + x.a3*y.a3 + x.a4*y.a2 + x.a5*y.a1
  let c7 := x.a2*y.a5 + x.a3*y.a4 + x.a4*y.a3 + x.a5*y.a2
  let c8 := x.a3*y.a5 + x.a4*y.a4 + x.a5*y.a3
  let c9 := x.a4*y.a5 + x.a5*y.a4
  let c10 := x.a5*y.a5
  ⟨c0 - c6 + c9, c1 - c7 + c10, c2 - c8, c3 - c6, c4 - c7, c5 - c8⟩⟩
end Z9
open Z9

/-- ζ 的次方，指數看除以 9 的餘數 -/
def z : Fin 9 → Z9
  | 0 => ⟨1,0,0,0,0,0⟩ | 1 => ⟨0,1,0,0,0,0⟩ | 2 => ⟨0,0,1,0,0,0⟩ | 3 => ⟨0,0,0,1,0,0⟩
  | 4 => ⟨0,0,0,0,1,0⟩ | 5 => ⟨0,0,0,0,0,1⟩
  | 6 => ⟨-1,0,0,-1,0,0⟩ | 7 => ⟨0,-1,0,0,-1,0⟩ | 8 => ⟨0,0,-1,0,0,-1⟩
/-- 指數相加就是相乘，九個次方互不相同：ζ 真的是九次單位根 -/
theorem z_mul : ∀ m n, z m * z n = z (m + n) := by decide
theorem z_distinct : ∀ m n, z m = z n → m = n := by decide

/-- 第 m 個波：每走一格轉 m 個 40 度 -/
def wave (m : Fin 9) : Fin 9 → Z9 := fun x => z (m * x)

/-- **九個波都是本徵態**：相加的本徵值是 ζᵐ + ζ⁻ᵐ（代入複數就是 2cos 40°m） -/
theorem nine_waves_sum : ∀ m x, sumOp (wave m) x = (z m + z (0 - m)) * wave m x := by
  decide +kernel
/-- 相減的本徵值是 ζᵐ − ζ⁻ᵐ（代入複數就是 2i·sin 40°m） -/
theorem nine_waves_dif : ∀ m x, difOp (wave m) x = (z m - z (0 - m)) * wave m x := by
  decide +kernel

/-- 九項的和 -/
def sum9 (f : Fin 9 → Z9) : Z9 := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
/-- 九個波湊得出每一格的單點函數（乘 9），所以沒有漏掉別的本徵態 -/
theorem complete : ∀ x y, sum9 (fun m => z (0 - m * y) * wave m x) =
    if x = y then ofInt 9 else ofInt 0 := by decide +kernel

/-! ## 3. 哪些能階重合 -/

/-- 相加：m 和 −m 同能量，此外都不同，所以九個態是 1、2、2、2、2 -/
theorem sum_pairs : ∀ m n, z m + z (0 - m) = z n + z (0 - n) ↔ n = m ∨ n = 0 - m := by
  decide +kernel
/-- 相減：九個本徵值全部不同，成對的能階被拆開 -/
theorem dif_split : ∀ m n, z m - z (0 - m) = z n - z (0 - n) → m = n := by decide +kernel

/-- 三格環的三個波，用 ω = ζ³ 寫 -/
def wave3 (k : Fin 3) : Fin 3 → Z9 := fun i => z (3 * rep k * rep i)
/-- 三格環的能階：相加是 2、−1、−1；D 是 0、ω − ω²、ω² − ω -/
theorem three_levels :
    (∀ i, sumOp (wave3 0) i = ofInt 2 * wave3 0 i) ∧
    (∀ i, sumOp (wave3 1) i = ofInt (-1) * wave3 1 i) ∧
    (∀ i, sumOp (wave3 2) i = ofInt (-1) * wave3 2 i) ∧
    (∀ i, difOp (wave3 0) i = ofInt 0 * wave3 0 i) ∧
    (∀ i, difOp (wave3 1) i = (z 3 - z 6) * wave3 1 i) ∧
    (∀ i, difOp (wave3 2) i = (z 6 - z 3) * wave3 2 i) := by decide +kernel
/-- (ω − ω²)² = −3，所以 H = i·D 的能階平方是 3，也就是 ±√3 -/
theorem sqrt3 : (z 3 - z 6) * (z 3 - z 6) = ofInt (-3) ∧
    (z 6 - z 3) * (z 6 - z 3) = ofInt (-3) := by decide

/-- 三格環的第 k 個波，拉上去就是九格環的第 3k 個波 -/
theorem lift_wave : ∀ k x, lift (wave3 k) x = wave (3 * rep k) x := by decide +kernel

/-- **相加：九格環的能階屬於 {2, −1}，恰好在 m = 0、3、6** -/
theorem coincide_sum : ∀ m, (z m + z (0 - m) = ofInt 2 ∨ z m + z (0 - m) = ofInt (-1)) ↔
    cls m = 0 := by decide +kernel
/-- **相減：九格環的能階屬於三格環的三個值，恰好在 m = 0、3、6** -/
theorem coincide_dif : ∀ m, (z m - z (0 - m) = ofInt 0 ∨ z m - z (0 - m) = z 3 - z 6 ∨
    z m - z (0 - m) = z 6 - z 3) ↔ cls m = 0 := by decide +kernel

/-- 壓成三組：把同組的三格加起來 -/
def press (f : Fin 9 → Z9) (i : Fin 3) : Z9 := f (rep i) + f (rep i + 3) + f (rep i + 6)
/-- **其餘六個波壓成三組後恰好是 0；重合的三個不會** -/
theorem others_vanish : ∀ m, (∀ i, press (wave m) i = ofInt 0) ↔ cls m ≠ 0 := by decide +kernel

/-- 其餘六個相加的本徵值都滿足 E³ − 3E + 1 = 0（它們不是 2 或 −1，見 `coincide_sum`） -/
theorem others_cubic : ∀ m, cls m ≠ 0 →
    (z m + z (0 - m)) * (z m + z (0 - m)) * (z m + z (0 - m)) + ofInt 1 =
      ofInt 3 * (z m + z (0 - m)) := by decide +kernel

end CubeToSU3.RingNine

import CubeToSU3.RingNine
/-!
# 九格環獨有的三個能階：根的輪換（伽羅瓦）

E³ − 3E + 1 = 0 的三個根是 1.53、0.35、−1.88。把 E 換成 E² − 2，三個根輪換一圈。
只用 Lean 核心和 `RingNine`，沒有 sorry。

- `double_angle`：E ↦ E² − 2 就是波數 m ↦ 2m（1 → 2 → 4 → 8 = −1）
- `s_mul`、`s_three`、`s_fixed`：換根 σ 保持加法和乘法，做三次回原位，只有整數不動
- `roots_three`：在 ℤ[E] 裡，方程的根恰好是這三個
- `aut_exact`：保持加法、乘法和 1 的換法恰好三個：不動、σ、σ²，也就是三格輪換

這裡處理的是整數環 ℤ[E]，ℚ(E) 的陳述沒有另外寫成 Lean。
-/

set_option maxRecDepth 20000

namespace CubeToSU3.RootCycle
open RingNine RingNine.Z9

/-! ## 1. 九格環上的樣子 -/

/-- 第 m 個波的能階（兩個方向相加）-/
def lev (m : Fin 9) : Z9 := z m + z (0 - m)
/-- 能階平方減 2，就是波數加倍 -/
theorem double_angle : ∀ m, lev m * lev m - ofInt 2 = lev (2 * m) := by decide +kernel
/-- 1 → 2 → 4 → 1（8 = −1，能階和 1 相同） -/
theorem ring_cycle : lev 1 * lev 1 - ofInt 2 = lev 2 ∧ lev 2 * lev 2 - ofInt 2 = lev 4 ∧
    lev 4 * lev 4 - ofInt 2 = lev 1 := by decide +kernel
theorem ring_distinct : lev 1 ≠ lev 2 ∧ lev 2 ≠ lev 4 ∧ lev 4 ≠ lev 1 := by decide +kernel
/-- 與三格環重合的能階 2 和 −1 則是自己換成自己 -/
theorem shared_fixed : lev 0 * lev 0 - ofInt 2 = lev 0 ∧ lev 3 * lev 3 - ofInt 2 = lev 3 := by
  decide +kernel

/-! ## 2. ℤ[E]，E³ = 3E − 1 -/

/-- a + b E + c E² -/
@[ext] structure ZE where
  (a b c : Int)
  deriving DecidableEq

namespace ZE
instance : Add ZE := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Sub ZE := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
/-- 乘開後用 E³ = 3E − 1、E⁴ = 3E² − E 化簡 -/
instance : Mul ZE := ⟨fun x y =>
  ⟨x.a * y.a - (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 3 * (x.b * y.c + x.c * y.b) - x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + 3 * (x.c * y.c)⟩⟩
def int (n : Int) : ZE := ⟨n, 0, 0⟩
@[simp] theorem add_a (x y : ZE) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZE) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : ZE) : (x + y).c = x.c + y.c := rfl
@[simp] theorem sub_a (x y : ZE) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZE) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : ZE) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_a (x y : ZE) : (x * y).a = x.a * y.a - (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : ZE) :
    (x * y).b = x.a * y.b + x.b * y.a + 3 * (x.b * y.c + x.c * y.b) - x.c * y.c := rfl
@[simp] theorem mul_c (x y : ZE) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a + 3 * (x.c * y.c) := rfl
end ZE
open ZE

/-- 三個根：E、E² − 2、2 − E − E² -/
def root : Fin 3 → ZE
  | 0 => ⟨0, 1, 0⟩ | 1 => ⟨-2, 0, 1⟩ | 2 => ⟨2, -1, -1⟩
def f (x : ZE) : ZE := x * x * x - int 3 * x + int 1
theorem root_ok : ∀ k, f (root k) = int 0 := by decide
theorem root_distinct : ∀ j k, root j = root k → j = k := by decide
/-- **換一次根，就是在三格環上走一格** -/
theorem root_step : ∀ k, root k * root k - int 2 = root (k + 1) := by decide
/-- 根與係數：和是 0、兩兩乘積的和是 −3、乘積是 −1 -/
theorem vieta : root 0 + root 1 + root 2 = int 0 ∧
    root 0 * root 1 + root 1 * root 2 + root 2 * root 0 = int (-3) ∧
    root 0 * root 1 * root 2 = int (-1) := by decide
/-- 小數的位置：x³ − 3x + 1 在三個小區間兩端變號（用 100 倍的整數寫） -/
def g (n : Int) : Int := n ^ 3 - 30000 * n + 1000000
theorem decimals : g 153 < 0 ∧ 0 < g 154 ∧ 0 < g 34 ∧ g 35 < 0 ∧ g (-188) < 0 ∧ 0 < g (-187) := by
  decide

/-! ## 3. 換根 σ：E ↦ E² − 2 -/

def s (x : ZE) : ZE := ⟨x.a - 2 * x.b + 4 * x.c, -x.c, x.b - x.c⟩
theorem s_root : ∀ k, s (root k) = root (k + 1) := by decide
theorem s_int (n : Int) : s (int n) = int n := by ext <;> simp [s, int]
theorem s_add (x y : ZE) : s (x + y) = s x + s y := by ext <;> simp [s] <;> omega

macro "poly" : tactic => `(tactic| (
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega))

/-- **σ 保持乘法**，所以任何整數係數的關係換根後仍成立 -/
theorem s_mul (x y : ZE) : s (x * y) = s x * s y := by
  have h : ∀ x, s x = ⟨x.a - (x.b + x.b) + (x.c + x.c + x.c + x.c), -x.c, x.b - x.c⟩ := by
    intro x; ext <;> simp only [s] <;> omega
  rw [h, h, h]
  ext <;> simp only [mul_a, mul_b, mul_c, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg] <;> omega
/-- 做三次回原位，做一次、兩次都不是不動 -/
theorem s_three (x : ZE) : s (s (s x)) = x := by ext <;> simp only [s] <;> omega
theorem s_order : s (root 0) ≠ root 0 ∧ s (s (root 0)) ≠ root 0 := by decide
/-- 換根後不變的只有整數 -/
theorem s_fixed (x : ZE) : s x = x ↔ ∃ n, x = int n := by
  constructor
  · intro h
    have h1 := congrArg ZE.b h; have h2 := congrArg ZE.c h
    simp only [s] at h1 h2
    exact ⟨x.a, by ext <;> simp only [int] <;> omega⟩
  · rintro ⟨n, rfl⟩; exact s_int n

/-! ## 4. 根恰好三個 -/

/-- 除以 2 的餘數構成八個元素的體，所以乘積是偶數時必有一個是偶數 -/
theorem even_or (x y : ZE) (h : x * y = int 0) :
    (x.a % 2 = 0 ∧ x.b % 2 = 0 ∧ x.c % 2 = 0) ∨ (y.a % 2 = 0 ∧ y.b % 2 = 0 ∧ y.c % 2 = 0) := by
  have key : ∀ a b c p q r : Fin 2,
      (a.val * p.val + b.val * r.val + c.val * q.val) % 2 = 0 →
      (a.val * q.val + b.val * p.val + b.val * r.val + c.val * q.val + c.val * r.val) % 2 = 0 →
      (a.val * r.val + b.val * q.val + c.val * p.val + c.val * r.val) % 2 = 0 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 0) := by decide
  obtain ⟨a, b, c⟩ := x; obtain ⟨p, q, r⟩ := y
  have split : ∀ n : Int, ∃ (k : Int) (e : Fin 2), n = 2 * k + (e.val : Int) := fun n =>
    ⟨n / 2, ⟨(n % 2).toNat, by omega⟩, by simp only []; omega⟩
  have ha := congrArg ZE.a h; have hb := congrArg ZE.b h; have hc := congrArg ZE.c h
  simp only [mul_a, mul_b, mul_c, int] at ha hb hc
  obtain ⟨a', ea, rfl⟩ := split a; obtain ⟨b', eb, rfl⟩ := split b
  obtain ⟨c', ec, rfl⟩ := split c; obtain ⟨p', ep, rfl⟩ := split p
  obtain ⟨q', eq, rfl⟩ := split q; obtain ⟨r', er, rfl⟩ := split r
  have := key ea eb ec ep eq er
    (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm _ (2 : Int)] at ha; omega)
    (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm _ (2 : Int)] at hb; omega)
    (by simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm _ (2 : Int)] at hc; omega)
  rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3
  · left; simp only [Fin.val_zero]; omega
  · right; simp only [Fin.val_zero]; omega

def size (x : ZE) : Nat := x.a.natAbs + x.b.natAbs + x.c.natAbs
theorem size_zero (x : ZE) (h : size x = 0) : x = int 0 := by
  unfold size at h; ext <;> simp only [int] <;> omega

/-- **ℤ[E] 沒有零因子**：乘積是 0，就有一個是 0 -/
theorem no_zero_div (n : Nat) : ∀ x y : ZE, size x + size y ≤ n → x * y = int 0 →
    x = int 0 ∨ y = int 0 := by
  induction n with
  | zero => intro x y hs _; exact .inl (size_zero x (by omega))
  | succ n ih =>
    intro x y hs h
    by_cases hx : size x = 0
    · exact .inl (size_zero x hx)
    by_cases hy : size y = 0
    · exact .inr (size_zero y hy)
    have ha := congrArg ZE.a h; have hb := congrArg ZE.b h; have hc := congrArg ZE.c h
    rcases even_or x y h with e | e
    · obtain ⟨a, b, c⟩ := x
      obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by simp only [] at e; omega⟩
      obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by simp only [] at e; omega⟩
      obtain ⟨c', rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by simp only [] at e; omega⟩
      simp only [mul_a, mul_b, mul_c, int, Int.mul_assoc] at ha hb hc
      have := ih ⟨a', b', c'⟩ y (by simp only [size] at hs hx ⊢; omega)
        (by ext <;> simp only [mul_a, mul_b, mul_c, int] <;> omega)
      rcases this with t | t
      · left
        have t1 := congrArg ZE.a t; have t2 := congrArg ZE.b t; have t3 := congrArg ZE.c t
        simp only [int] at t1 t2 t3; ext <;> simp only [int] <;> omega
      · exact .inr t
    · obtain ⟨a, b, c⟩ := y
      obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by simp only [] at e; omega⟩
      obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by simp only [] at e; omega⟩
      obtain ⟨c', rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by simp only [] at e; omega⟩
      simp only [mul_a, mul_b, mul_c, int, Int.mul_left_comm _ (2 : Int)] at ha hb hc
      have := ih x ⟨a', b', c'⟩ (by simp only [size] at hs hy ⊢; omega)
        (by ext <;> simp only [mul_a, mul_b, mul_c, int] <;> omega)
      rcases this with t | t
      · exact .inl t
      · right
        have t1 := congrArg ZE.a t; have t2 := congrArg ZE.b t; have t3 := congrArg ZE.c t
        simp only [int] at t1 t2 t3; ext <;> simp only [int] <;> omega

/-- x³ − 3x + 1 = (x − r₀)(x − r₁)(x − r₂) -/
theorem factor (x : ZE) : f x = (x - root 0) * (x - root 1) * (x - root 2) := by
  obtain ⟨a, b, c⟩ := x
  ext <;> simp only [f, root, int, mul_a, mul_b, mul_c, sub_a, sub_b, sub_c, add_a, add_b, add_c] <;>
    poly

theorem eq_of_sub (x y : ZE) (h : x - y = int 0) : x = y := by
  have h1 := congrArg ZE.a h; have h2 := congrArg ZE.b h; have h3 := congrArg ZE.c h
  simp only [int, sub_a, sub_b, sub_c] at h1 h2 h3
  ext <;> omega

/-- **方程的根恰好是這三個** -/
theorem roots_three (x : ZE) : f x = int 0 ↔ ∃ k, x = root k := by
  constructor
  · intro h
    rw [factor] at h
    rcases no_zero_div _ _ _ (Nat.le_refl _) h with h | h
    · rcases no_zero_div _ _ _ (Nat.le_refl _) h with h | h
      · exact ⟨0, eq_of_sub _ _ h⟩
      · exact ⟨1, eq_of_sub _ _ h⟩
    · exact ⟨2, eq_of_sub _ _ h⟩
  · rintro ⟨k, rfl⟩; exact root_ok k

/-! ## 5. 換法恰好三個 -/

/-- 保持加法、乘法和 1 的換法 -/
structure Hom (φ : ZE → ZE) : Prop where
  add : ∀ x y, φ (x + y) = φ x + φ y
  mul : ∀ x y, φ (x * y) = φ x * φ y
  one : φ (int 1) = int 1

/-- 做 k 次 σ -/
def pow (k : Fin 3) (x : ZE) : ZE := match k with
  | 0 => x | 1 => s x | 2 => s (s x)

theorem hom_nat {φ} (h : Hom φ) : ∀ n : Nat, φ (int n) = int n
  | 0 => by
    have := h.add (int 0) (int 0)
    have e : int 0 + int 0 = int 0 := rfl
    rw [e] at this
    have h1 := congrArg ZE.a this; have h2 := congrArg ZE.b this; have h3 := congrArg ZE.c this
    simp only [add_a, add_b, add_c] at h1 h2 h3
    show φ (int 0) = int 0
    ext <;> simp only [int] at * <;> omega
  | n + 1 => by
    have e : int ((n + 1 : Nat) : Int) = int n + int 1 := by ext <;> simp [int]
    rw [e, h.add, hom_nat h n, h.one]
theorem hom_int {φ} (h : Hom φ) (n : Int) : φ (int n) = int n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hom_nat h k
  · have := h.add (int (-k)) (int k)
    have e : int (-k) + int k = int (0 : Nat) := by ext <;> simp [int] <;> omega
    rw [e, hom_nat h, hom_nat h] at this
    have h1 := congrArg ZE.a this; have h2 := congrArg ZE.b this; have h3 := congrArg ZE.c this
    simp only [add_a, add_b, add_c, int] at h1 h2 h3
    ext <;> simp only [int] <;> omega

theorem expand (x : ZE) : x = int x.a + int x.b * root 0 + int x.c * (root 0 * root 0) := by
  ext <;> simp [int, root]

theorem pow_hom : ∀ k, Hom (pow k)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | 1 => ⟨s_add, s_mul, s_int 1⟩
  | 2 => ⟨fun x y => by simp only [pow, s_add], fun x y => by simp only [pow, s_mul], rfl⟩
theorem pow_root : ∀ k, pow k (root 0) = root k := by decide

/-- **換法恰好三個：不動、σ、σ²** -/
theorem aut_exact (φ : ZE → ZE) : Hom φ ↔ ∃ k, ∀ x, φ x = pow k x := by
  constructor
  · intro h
    have e : root 0 * root 0 * root 0 + int 1 = int 3 * root 0 := by decide
    have e' := congrArg φ e
    rw [h.add, h.mul, h.mul, h.mul, h.one, hom_int h] at e'
    have r : f (φ (root 0)) = int 0 := by
      have h1 := congrArg ZE.a e'; have h2 := congrArg ZE.b e'; have h3 := congrArg ZE.c e'
      rw [add_a] at h1; rw [add_b] at h2; rw [add_c] at h3
      unfold f
      ext
      · rw [add_a, sub_a]; simp only [int] at *; omega
      · rw [add_b, sub_b]; simp only [int] at *; omega
      · rw [add_c, sub_c]; simp only [int] at *; omega
    obtain ⟨k, hk⟩ := (roots_three _).1 r
    refine ⟨k, fun x => ?_⟩
    have p := pow_hom k
    rw [expand x, h.add, h.add, h.mul, h.mul, h.mul, hom_int h, hom_int h, hom_int h, hk,
      p.add, p.add, p.mul, p.mul, p.mul, hom_int p, hom_int p, hom_int p, pow_root]
  · rintro ⟨k, hk⟩
    have : φ = pow k := funext hk
    rw [this]; exact pow_hom k

/-- 接連做就是次數相加（除以 3 的餘數）：這個群就是三格輪換 -/
theorem pow_add : ∀ j k x, pow j (pow k x) = pow (j + k) x
  | 0, 0, _ | 0, 1, _ | 0, 2, _ | 1, 0, _ | 1, 1, _ | 2, 0, _ => rfl
  | 1, 2, x => s_three x
  | 2, 1, x => s_three x
  | 2, 2, x => by show s (s (s (s x))) = s x; rw [s_three]
theorem pow_distinct : ∀ j k, (∀ x, pow j x = pow k x) → j = k := by
  intro j k h; have := h (root 0); rw [pow_root, pow_root] at this; exact root_distinct j k this

end CubeToSU3.RootCycle

/-!
# 玄空飛星（下卦、替卦）的群結構，以及它和立體易的關係

各節編號沿用作者的推導筆記（未收錄在 repo），所以跳過第 9 節。只處理排列結構，不涉及吉凶，也不能證明風水有效。

只用 Lean 核心，不需要 Mathlib，也不依賴 `CubeToSU3` 其他檔案，可以單獨編譯（Lean 4.16.0）。
有限的檢查用 `decide` 或 `decide +kernel`（由 Lean 核心計算，不增加公理）；
「任意函數」「任意對應」「任意九張盤」這幾類敘述另外寫推理，不是窮舉。

## 約定
- 星數、宮位、運數都是 `Fin 9`，也就是除以 9 的餘數，9 當作 0。
- 一個飛法是 `(u, 順?)`：`true` = 順飛、`false` = 逆飛；入中的星是 u + 5。
- 三爻卦是 `Fin 8`，bit2 = 初爻、bit1 = 二爻、bit0 = 三爻（和 `DaguaCube`、`CubeS4` 相同）。
- 替星用沈竹礽一系的口訣（子癸並甲申，貪狼一路行），順逆照下卦，5 入中不替。

## 主要定理
- 飛法成群、就是 D₉：`act_mul`、`mul_assoc'`、`inv_mul'`、`dihedral`、`nonagon_iff`
- 下卦盤 144 種、不成群、生成 324：`xia_144`、`xia_no_one`、`xia_not_closed`、`xia_products`、`xia_generates`
- 組合數公式：`occ_formula`（任意九張盤）、`xia_8k9`、`k_values`、`xia_73_41`
- 和立方體：`N_cuo`、`cube_syms`、`shared_only_two`、`cub_orders`、`step_cubed`、`shadow_S3`
- 兩條連結不相容：`keep_heshi`、`keep_shadow`、`each_link_exists`
- 替卦：`tau_spec`、`tau_image`、`tau_not_move`、`tau_not_cube`、`tau_heshi`、`ti_114`、`ti_generates`、
  `ti_counts`、`ti_vs_xia`、`ti_patterns`、`wang_kept`
-/

set_option maxRecDepth 20000

namespace CubeToSU3.FlyingStar

/-! ## 0. 有限型別的窮舉工具 -/

/-- 一張列出全部元素的表 -/
class Enum (α : Type) where
  all : List α
  mem : ∀ x : α, x ∈ all

instance : Enum Bool := ⟨[true, false], by decide⟩
instance : Enum (Fin 3) := ⟨[0, 1, 2], by decide⟩
instance : Enum (Fin 8) := ⟨[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩
instance : Enum (Fin 9) := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 0], by decide⟩

instance {α β : Type} [Enum α] [Enum β] : Enum (α × β) where
  all := (Enum.all : List α).flatMap fun a => (Enum.all : List β).map fun b => (a, b)
  mem := fun (a, b) => List.mem_flatMap.2 ⟨a, Enum.mem a, List.mem_map.2 ⟨b, Enum.mem b, rfl⟩⟩

scoped instance {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ (Enum.all : List α), p x)
    ⟨fun h x => h x (Enum.mem x), fun h x _ => h x⟩

scoped instance {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (∃ x ∈ (Enum.all : List α), p x)
    ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Enum.mem x, h⟩⟩

/-- 滿足 p 的元素有幾個 -/
def card {α : Type} [Enum α] (p : α → Prop) [DecidablePred p] : Nat :=
  (Enum.all : List α).countP fun x => decide (p x)

/-! ## 1–2. 飛法成群，就是正九邊形的對稱群 D₉ -/

/-- 飛法 (u, 順?) -/
abbrev Mv := Fin 9 × Bool

/-- 飛到 p 宮的星：F(p) = a ± (p − 5)，其中 a = u + 5 -/
def act (x : Mv) (p : Fin 9) : Fin 9 :=
  if x.2 then (x.1 + 5) + (p - 5) else (x.1 + 5) - (p - 5)

/-- (u, d)·(v, e) = (u + d·v, d·e) -/
def mul (x y : Mv) : Mv := (if x.2 then x.1 + y.1 else x.1 - y.1, x.2 == y.2)
local infixl:70 " ⬝ " => mul

/-- 不動：洛書原盤，5 入中順飛 -/
def one : Mv := (0, true)
/-- 反過來做 -/
def inv (x : Mv) : Mv := if x.2 then (0 - x.1, true) else x
/-- 順飛一步：x ↦ x + 1 -/
def step : Mv := (1, true)
/-- 合十：5 入中逆飛 -/
def heshi : Mv := (0, false)

/-- 乘法就是「先做 y 再做 x」 -/
theorem act_mul : ∀ (x y : Mv) (p : Fin 9), act (x ⬝ y) p = act x (act y p) := by decide +kernel
/-- 中宮的星是 u + 5；不動真的不動；合十是 x ↦ 10 − x；順飛一步是 x ↦ x + 1 -/
theorem act_center : ∀ x : Mv, act x 5 = x.1 + 5 := by decide
theorem act_one : ∀ p, act one p = p := by decide
theorem act_heshi : ∀ p, act heshi p = 10 - p := by decide
theorem act_step : ∀ p, act step p = p + 1 := by decide

/-- 群的公理：單位元、反元素、結合律 -/
theorem one_mul' : ∀ x : Mv, one ⬝ x = x := by decide
theorem mul_one' : ∀ x : Mv, x ⬝ one = x := by decide
theorem inv_mul' : ∀ x : Mv, inv x ⬝ x = one := by decide
theorem mul_inv' : ∀ x : Mv, x ⬝ inv x = one := by decide
theorem mul_assoc' : ∀ x y z : Mv, x ⬝ y ⬝ z = x ⬝ (y ⬝ z) := by decide +kernel
/-- 不可交換 -/
theorem not_comm : step ⬝ heshi ≠ heshi ⬝ step := by decide
/-- 不同的飛法給出不同的盤 -/
theorem act_faithful : ∀ x y : Mv, (∀ p, act x p = act y p) → x = y := by decide +kernel
/-- 恰好 18 個 -/
theorem mv_card : (Enum.all : List Mv).length = 18 ∧ (Enum.all : List Mv).Nodup := by decide

/-- 連做 n 次 -/
def pw (x : Mv) : Nat → Mv
  | 0 => one
  | n + 1 => pw x n ⬝ x

/-- D₉ 的標準寫法：r⁹ = 1（而且更少次不行）、s² = 1、s r s = r⁻¹，每個元素都是 rⁿ 或 rⁿ s -/
theorem dihedral :
    pw step 9 = one ∧ (∀ n : Fin 9, n ≠ 0 → pw step n.val ≠ one) ∧
    heshi ⬝ heshi = one ∧ heshi ⬝ step ⬝ heshi = inv step ∧
    (∀ x : Mv, ∃ n : Fin 9, x = pw step n.val ∨ x = pw step n.val ⬝ heshi) := by decide +kernel

/-- 逆飛做兩次回到原位 -/
theorem ni_twice : ∀ u : Fin 9, (u, false) ⬝ (u, false) = one := by decide

/-- 正九邊形的對稱：九個頂點的一對一搬動，相鄰的仍然相鄰 -/
def IsNonagonSym (f : Fin 9 → Fin 9) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ∀ x, f (x + 1) = f x + 1 ∨ f (x + 1) = f x - 1

/-- 飛法恰好就是正九邊形的全部對稱（f 是任意函數，不是只查 18 個） -/
theorem nonagon_iff (f : Fin 9 → Fin 9) : IsNonagonSym f ↔ ∃ x : Mv, ∀ p, act x p = f p := by
  constructor
  · intro ⟨hi, hs⟩
    have L : ∀ a b c : Fin 9, (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) → c ≠ a →
        (b = a + 1 → c = b + 1) ∧ (b = a - 1 → c = b - 1) := by decide +kernel
    have ne : ∀ x : Fin 9, x + 1 + 1 ≠ x := by decide
    have S : ∀ x, (f (x + 1) = f x + 1 → f (x + 1 + 1) = f (x + 1) + 1) ∧
        (f (x + 1) = f x - 1 → f (x + 1 + 1) = f (x + 1) - 1) := fun x =>
      L _ _ _ (hs x) (hs (x + 1)) fun h => ne x (hi _ _ h)
    have G : ∀ a : Fin 9, (∀ q : Fin 9, act (a, true) q = a + q) ∧
        (∀ q : Fin 9, act (a - 1, false) q = a - q) := by decide +kernel
    rcases hs 0 with h0 | h0
    · have h1 := (S 0).1 h0
      have h2 := (S 1).1 h1
      have h3 := (S 2).1 h2
      have h4 := (S 3).1 h3
      have h5 := (S 4).1 h4
      have h6 := (S 5).1 h5
      have h7 := (S 6).1 h6
      refine ⟨(f 0, true), fun p => ?_⟩
      rw [(G _).1]
      have T : ∀ a b c d e g h i j : Fin 9, b = a + 1 → c = b + 1 → d = c + 1 → e = d + 1 →
          g = e + 1 → h = g + 1 → i = h + 1 → j = i + 1 →
          a = a + 0 ∧ b = a + 1 ∧ c = a + 2 ∧ d = a + 3 ∧ e = a + 4 ∧ g = a + 5 ∧ h = a + 6 ∧
          i = a + 7 ∧ j = a + 8 := by
        intro a b c d e g h i j hb hc hd he hg hh hi hj
        subst hb hc hd he hg hh hi hj
        revert a; decide
      have ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := T _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
      exact (match p with
        | 0 => t0.symm | 1 => t1.symm | 2 => t2.symm | 3 => t3.symm | 4 => t4.symm
        | 5 => t5.symm | 6 => t6.symm | 7 => t7.symm | 8 => t8.symm)
    · have h1 := (S 0).2 h0
      have h2 := (S 1).2 h1
      have h3 := (S 2).2 h2
      have h4 := (S 3).2 h3
      have h5 := (S 4).2 h4
      have h6 := (S 5).2 h5
      have h7 := (S 6).2 h6
      refine ⟨(f 0 - 1, false), fun p => ?_⟩
      rw [(G _).2]
      have T : ∀ a b c d e g h i j : Fin 9, b = a - 1 → c = b - 1 → d = c - 1 → e = d - 1 →
          g = e - 1 → h = g - 1 → i = h - 1 → j = i - 1 →
          a = a - 0 ∧ b = a - 1 ∧ c = a - 2 ∧ d = a - 3 ∧ e = a - 4 ∧ g = a - 5 ∧ h = a - 6 ∧
          i = a - 7 ∧ j = a - 8 := by
        intro a b c d e g h i j hb hc hd he hg hh hi hj
        subst hb hc hd he hg hh hi hj
        revert a; decide
      have ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := T _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7
      exact (match p with
        | 0 => t0.symm | 1 => t1.symm | 2 => t2.symm | 3 => t3.symm | 4 => t4.symm
        | 5 => t5.symm | 6 => t6.symm | 7 => t7.symm | 8 => t8.symm)
  · intro ⟨x, hx⟩
    have e : act x = f := funext hx
    have A : ∀ x : Mv, (∀ a b, act x a = act x b → a = b) ∧
        ∀ a, act x (a + 1) = act x a + 1 ∨ act x (a + 1) = act x a - 1 := by decide +kernel
    exact e ▸ A x

/-! ### 山盤 × 向盤：D₉ × D₉ -/

abbrev Mv2 := Mv × Mv
def mul2 (x y : Mv2) : Mv2 := (x.1 ⬝ y.1, x.2 ⬝ y.2)
local infixl:70 " ⊗ " => mul2
def one2 : Mv2 := (one, one)

/-- 兩張沒有重複的表，配對後也沒有重複 -/
theorem nodup_prod {α β : Type} [Enum α] [Enum β] (ha : (Enum.all : List α).Nodup)
    (hb : (Enum.all : List β).Nodup) : (Enum.all : List (α × β)).Nodup := by
  show List.Pairwise _ (List.flatMap _ _)
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => List.pairwise_map.2 (hb.imp fun h e => h (congrArg Prod.snd e)),
    ha.imp fun h x hx y hy e => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
  exact h (congrArg Prod.fst e)

/-- 共 324 個，表裡沒有重複 -/
theorem mv2_card : (Enum.all : List Mv2).length = 324 ∧ (Enum.all : List Mv2).Nodup :=
  ⟨by decide +kernel, nodup_prod mv_card.2 mv_card.2⟩

/-! ## 3. 二十四山與下卦盤 -/

/-- 二十四山（拼音） -/
inductive Shan
  | /-- 壬 -/ ren | /-- 子 -/ zi | /-- 癸 -/ gui | /-- 丑 -/ chou | /-- 艮 -/ gen | /-- 寅 -/ yin
  | /-- 甲 -/ jia | /-- 卯 -/ mao | /-- 乙 -/ yi | /-- 辰 -/ chen | /-- 巽 -/ xun | /-- 巳 -/ si
  | /-- 丙 -/ bing | /-- 午 -/ wu | /-- 丁 -/ ding | /-- 未 -/ wei | /-- 坤 -/ kun | /-- 申 -/ shen
  | /-- 庚 -/ geng | /-- 酉 -/ you | /-- 辛 -/ xin | /-- 戌 -/ xu | /-- 乾 -/ qian | /-- 亥 -/ hai
  deriving DecidableEq
open Shan

instance : Enum Shan where
  all := [ren, zi, gui, chou, gen, yin, jia, mao, yi, chen, xun, si,
          bing, wu, ding, wei, kun, shen, geng, you, xin, xu, qian, hai]
  mem := by intro x; cases x <;> decide

/-- 山所在宮的洛書數（離宮 9 記作 0） -/
def gong : Shan → Fin 9
  | ren | zi | gui => 1      -- 坎
  | chou | gen | yin => 8    -- 艮
  | jia | mao | yi => 3      -- 震
  | chen | xun | si => 4     -- 巽
  | bing | wu | ding => 0    -- 離（9）
  | wei | kun | shen => 2    -- 坤
  | geng | you | xin => 7    -- 兌
  | xu | qian | hai => 6     -- 乾

/-- 元龍：0 = 地元、1 = 天元、2 = 人元 -/
def yuan : Shan → Fin 3
  | ren | chou | jia | chen | bing | wei | geng | xu => 0
  | zi | gen | mao | xun | wu | kun | you | qian => 1
  | gui | yin | yi | si | ding | shen | xin | hai => 2

/-- 24 山和（非中宮的宮, 元龍）一一對應 -/
theorem shan_param : (Enum.all : List Shan).length = 24 ∧ (∀ n, gong n ≠ 5) ∧
    (∀ s : Fin 9, ∀ e : Fin 3, s ≠ 5 → ∃ n, gong n = s ∧ yuan n = e) ∧
    (∀ m n, gong m = gong n → yuan m = yuan n → m = n) := by decide +kernel

/-- 洛書數是奇數（0 代表 9，是奇數） -/
def odd (x : Fin 9) : Bool := x.val == 0 || x.val % 2 == 1

/-- 順逆：奇數宮地元順、天人元逆；偶數宮相反 -/
def dir (p : Fin 9) (e : Fin 3) : Bool := odd p == (e == 0)

/-- 坐山 n、運 r：入中的山星與向星 -/
def shanStar (n : Shan) (r : Fin 9) : Fin 9 := r + gong n - 5
def xiangStar (n : Shan) (r : Fin 9) : Fin 9 := r + (10 - gong n) - 5

/-- 順逆看入中的星在本宮的同元龍；5 入中時改看坐山（向首）自己 -/
def shanDir (n : Shan) (r : Fin 9) : Bool :=
  dir (if shanStar n r = 5 then gong n else shanStar n r) (yuan n)
def xiangDir (n : Shan) (r : Fin 9) : Bool :=
  dir (if xiangStar n r = 5 then 10 - gong n else xiangStar n r) (yuan n)

/-- a 入中、方向 d 的盤 -/
def board (a : Fin 9) (d : Bool) : Mv := (a - 5, d)
theorem board_center : ∀ a d, act (board a d) 5 = a := by decide

/-- 下卦：(山盤, 向盤) -/
def xia (n : Shan) (r : Fin 9) : Mv2 :=
  (board (shanStar n r) (shanDir n r), board (xiangStar n r) (xiangDir n r))

/-- 入中兩星的恆等式：a + b = 2r、a − b = 2s − 1 -/
theorem sum_diff : ∀ n r, shanStar n r + xiangStar n r = 2 * r ∧
    shanStar n r - xiangStar n r = 2 * gong n - 1 := by decide +kernel

/-- 由 (a, b) 反推得出運和坐宮 -/
theorem stars_determine : ∀ m n q r, shanStar m q = shanStar n r → xiangStar m q = xiangStar n r →
    q = r ∧ gong m = gong n := by
  have R : ∀ n r, 5 * (shanStar n r + xiangStar n r) = r := by decide +kernel
  have S : ∀ n r, 5 * (shanStar n r - xiangStar n r + 1) = gong n := by decide +kernel
  intro m n q r h1 h2
  exact ⟨by rw [← R m q, h1, h2, R], by rw [← S m q, h1, h2, S]⟩

/-- 同宮三山：天元、人元的盤完全相同，地元的順逆全部相反 -/
theorem yuan_dirs : ∀ m n r, gong m = gong n →
    (yuan m = 1 → yuan n = 2 → xia m r = xia n r) ∧
    (yuan m = 0 → yuan n ≠ 0 → shanDir m r = !shanDir n r ∧ xiangDir m r = !xiangDir n r) := by
  decide +kernel

/-- 某個組合有沒有出現在 216 張下卦盤裡 -/
def InXia (x : Mv2) : Prop := ∃ n r, xia n r = x
instance : DecidablePred InXia := fun x => inferInstanceAs (Decidable (∃ n r, xia n r = x))

/-- 用反推公式直接判斷一個組合是不是下卦盤（s = 5(a − b + 1)、r = 5(a + b)） -/
def isXia (x : Mv2) : Bool :=
  let a := x.1.1 + 5
  let b := x.2.1 + 5
  let s := 5 * (a - b + 1)
  let da := odd (if a = 5 then s else a)
  let db := odd (if b = 5 then 10 - s else b)
  s != 5 && ((x.1.2 == da) == (x.2.2 == db))
theorem isXia_iff (x : Mv2) : InXia x ↔ isXia x = true := by
  constructor
  · have h : ∀ n r, isXia (xia n r) = true := by decide +kernel
    intro ⟨n, r, e⟩; exact e ▸ h n r
  · have h : ∀ x : Mv2, isXia x = true →
        ∃ n, xia n (5 * (x.1.1 + 5 + (x.2.1 + 5))) = x := by decide +kernel
    intro e; obtain ⟨n, hn⟩ := h x e; exact ⟨n, _, hn⟩

/-- 144 種的列表 -/
def xiaL : List Mv2 := (Enum.all : List Mv2).filter isXia

/-- 216 張盤只有 144 種 -/
theorem xia_144 : (Enum.all : List (Shan × Fin 9)).length = 216 ∧ card InXia = 144 := by
  refine ⟨by decide, ?_⟩
  have h : (Enum.all : List Mv2).countP isXia = 144 := by decide +kernel
  rw [← h]; unfold card; congr 1; funext x
  have := isXia_iff x
  cases e : isXia x <;> simp_all

/-- 「不動」不在裡面。理由：山向都 5 入中會逼出 s = 5，而中宮沒有坐山 -/
theorem xia_no_one : ¬ InXia one2 := by
  intro ⟨n, r, h⟩
  have key : ∀ s r : Fin 9, r + s - 5 - 5 = 0 → r + (10 - s) - 5 - 5 = 0 → s = 5 := by
    decide +kernel
  exact shan_param.2.1 n (key _ r (congrArg (fun x : Mv2 => x.1.1) h)
    (congrArg (fun x : Mv2 => x.2.1) h))

/-- 組合的編號（0 到 323），和一個 0/1 位元表的查詢；只是用來加快計算 -/
def code (x : Mv2) : Nat := x.1.1.val + 9 * x.2.1.val + 81 * x.1.2.toNat + 162 * x.2.2.toNat
def look (mask : Nat) (x : Mv2) : Bool := mask / 2 ^ code x % 2 == 1

/-- l 裡任取兩個相接，結果仍滿足 P 的有幾對 -/
def pairsIn (l : List Mv2) (P : Mv2 → Bool) : Nat :=
  (l.map fun x => l.countP fun y => P (x ⊗ y)).sum

/-- 144 × 144 = 20736 種相接，只有 9216 種仍在裡面，所以不封閉 -/
theorem xia_products : xiaL.length * xiaL.length = 20736 ∧ pairsIn xiaL isXia = 9216 := by
  have h : isXia = look 0x250d2169552d0d61483c2d696b4a5529694b5ae196b4b5a52a94b4a5ad70c4a1a42d2aa5a1ac29078 := funext (by decide +kernel)
  constructor
  · decide +kernel
  · unfold xiaL; rw [h]; decide +kernel
theorem xia_not_closed : ¬ ∀ x y, InXia x → InXia y → InXia (x ⊗ y) := by
  intro h
  exact absurd ((isXia_iff _).1 (h _ _ ⟨ren, 1, rfl⟩ ⟨ren, 1, rfl⟩)) (by decide)

/-! ### 生成全部 324 個 -/

/-- 由 S 反覆相接得到的全部動作。群有限，所以不用另外放反元素 -/
inductive Gen (S : Mv2 → Prop) : Mv2 → Prop
  | base {x} : S x → Gen S x
  | mul {x y} : Gen S x → Gen S y → Gen S (x ⊗ y)

/-- x 連做 n + 1 次 -/
def pw2 (x : Mv2) : Nat → Mv2
  | 0 => x
  | n + 1 => pw2 x n ⊗ x
theorem Gen.pw2 {S : Mv2 → Prop} {x : Mv2} (h : Gen S x) : ∀ n, Gen S (pw2 x n)
  | 0 => h
  | n + 1 => .mul (Gen.pw2 h n) h

/-- 只要拿得到四個動作（山盤一步、山盤合十、向盤一步、向盤合十），就拿得到全部 324 個 -/
theorem gen_all {S : Mv2 → Prop} (r1 : Gen S (step, one)) (s1 : Gen S (heshi, one))
    (r2 : Gen S (one, step)) (s2 : Gen S (one, heshi)) : ∀ x, Gen S x := by
  have W : ∀ x : Mv2, x =
      pw2 (step, one) (x.1.1 - 1).val ⊗ pw2 (heshi, one) x.1.2.toNat ⊗
        (pw2 (one, step) (x.2.1 - 1).val ⊗ pw2 (one, heshi) x.2.2.toNat) := by decide +kernel
  intro x
  rw [W x]
  exact .mul (.mul (r1.pw2 _) (s1.pw2 _)) (.mul (r2.pw2 _) (s2.pw2 _))

/-- 下卦盤生成整個 D₉ × D₉。四個動作各寫成兩、三張實際的盤相接，例如
    「山盤順飛一步、向盤不動」= 二運丑山 接 六運甲山 -/
theorem xia_generates : ∀ x, Gen InXia x := by
  refine gen_all ?_ ?_ ?_ ?_
  · rw [show ((step, one) : Mv2) = xia chou 2 ⊗ xia jia 6 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)
  · rw [show ((heshi, one) : Mv2) = xia ren 1 ⊗ xia chou 2 ⊗ xia jia 6 by decide]
    exact .mul (.mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)) (.base ⟨_, _, rfl⟩)
  · rw [show ((one, step) : Mv2) = xia ren 2 ⊗ xia chen 4 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)
  · rw [show ((one, heshi) : Mv2) = xia ren 1 ⊗ xia chou 2 ⊗ xia mao 6 by decide]
    exact .mul (.mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)) (.base ⟨_, _, rfl⟩)

/-! ## 4. 正交與重複：組合數公式（下卦、替卦共用） -/

theorem act_inv : ∀ x A, act x (act (inv x) A) = A := by decide +kernel

/-- 一順一逆：九宮的組合恰好是 A + B = a + b 那條線 -/
theorem line_opp (x y : Mv) (h : x.2 ≠ y.2) (A B : Fin 9) :
    (∃ p, act x p = A ∧ act y p = B) ↔ A + B = act x 5 + act y 5 := by
  have L : ∀ x y : Mv, x.2 ≠ y.2 → ∀ p, act x p + act y p = act x 5 + act y 5 := by
    decide +kernel
  have K : ∀ A B C : Fin 9, A + C = A + B → C = B := by decide
  constructor
  · rintro ⟨p, rfl, rfl⟩; exact L x y h p
  · intro e
    refine ⟨act (inv x) A, act_inv x A, K A _ _ ?_⟩
    have := L x y h (act (inv x) A)
    rw [act_inv] at this
    rw [this, e]

/-- 同順或同逆：九宮的組合恰好是 A − B = a − b 那條線 -/
theorem line_same (x y : Mv) (h : x.2 = y.2) (A B : Fin 9) :
    (∃ p, act x p = A ∧ act y p = B) ↔ A - B = act x 5 - act y 5 := by
  have L : ∀ x y : Mv, x.2 = y.2 → ∀ p, act x p - act y p = act x 5 - act y 5 := by
    decide +kernel
  have K : ∀ A B C : Fin 9, A - C = A - B → C = B := by decide
  constructor
  · rintro ⟨p, rfl, rfl⟩; exact L x y h p
  · intro e
    refine ⟨act (inv x) A, act_inv x A, K A _ _ ?_⟩
    have := L x y h (act (inv x) A)
    rw [act_inv] at this
    rw [this, e]

/-- 九個運的盤 C 裡，(山星, 向星) = q 有沒有出現在某一運的某一宮 -/
def Occ (C : Fin 9 → Mv2) (q : Fin 9 × Fin 9) : Prop :=
  ∃ r p, act (C r).1 p = q.1 ∧ act (C r).2 p = q.2
/-- 一順一逆的各運出現過的 a + b -/
def Sums (C : Fin 9 → Mv2) (c : Fin 9) : Prop :=
  ∃ r, (C r).1.2 ≠ (C r).2.2 ∧ c = act (C r).1 5 + act (C r).2 5
/-- 同順或同逆的各運出現過的 a − b -/
def Diffs (C : Fin 9 → Mv2) (c : Fin 9) : Prop :=
  ∃ r, (C r).1.2 = (C r).2.2 ∧ c = act (C r).1 5 - act (C r).2 5
instance (C) : DecidablePred (Occ C) := fun q =>
  inferInstanceAs (Decidable (∃ r p, act (C r).1 p = q.1 ∧ act (C r).2 p = q.2))
instance (C) : DecidablePred (Sums C) := fun c =>
  inferInstanceAs (Decidable (∃ r, (C r).1.2 ≠ (C r).2.2 ∧ c = act (C r).1 5 + act (C r).2 5))
instance (C) : DecidablePred (Diffs C) := fun c =>
  inferInstanceAs (Decidable (∃ r, (C r).1.2 = (C r).2.2 ∧ c = act (C r).1 5 - act (C r).2 5))

theorem occ_iff (C : Fin 9 → Mv2) (q : Fin 9 × Fin 9) :
    Occ C q ↔ Sums C (q.1 + q.2) ∨ Diffs C (q.1 - q.2) := by
  constructor
  · intro ⟨r, h⟩
    by_cases e : (C r).1.2 = (C r).2.2
    · exact .inr ⟨r, e, (line_same _ _ e _ _).1 h⟩
    · exact .inl ⟨r, e, (line_opp _ _ e _ _).1 h⟩
  · rintro (⟨r, e, h⟩ | ⟨r, e, h⟩)
    · exact ⟨r, (line_opp _ _ e _ _).2 h⟩
    · exact ⟨r, (line_same _ _ e _ _).2 h⟩

/-- 長方形裡，落在「P 的列」或「Q 的行」的格數（排容原理） -/
theorem countP_cross {α β : Type} (P : α → Bool) (Q : β → Bool) (l₁ : List α) (l₂ : List β) :
    (l₁.flatMap fun a => l₂.map fun b => (a, b)).countP (fun q => P q.1 || Q q.2)
      + l₁.countP P * l₂.countP Q = l₁.countP P * l₂.length + l₁.length * l₂.countP Q := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons]
    cases h : P a
    · have e : ((fun q : α × β => P q.1 || Q q.2) ∘ fun b => (a, b)) = Q := by
        funext b; simp [h]
      rw [e, List.countP_cons_of_neg _ _ (by simp [h]), Nat.add_mul]
      omega
    · have e : ((fun q : α × β => P q.1 || Q q.2) ∘ fun b => (a, b)) = fun _ => true := by
        funext b; simp [h]
      rw [e, List.countP_cons_of_pos _ _ h, List.countP_true, Nat.add_mul, Nat.add_mul,
        Nat.add_mul]
      omega

/-- (A, B) ↦ (A + B, A − B) 是 81 格的重排（因為 2 對 9 可逆） -/
theorem sum_diff_perm :
    ((Enum.all : List (Fin 9 × Fin 9)).map fun q => (q.1 + q.2, q.1 - q.2)).Perm Enum.all := by
  decide +kernel

/-- **組合數公式**：任意九張盤都有 組合數 = 9σ + 9δ − σδ
    （σ = 不同的 a + b 有幾種、δ = 不同的 a − b 有幾種；移項寫成加法） -/
theorem occ_formula (C : Fin 9 → Mv2) :
    card (Occ C) + card (Sums C) * card (Diffs C) = 9 * card (Sums C) + 9 * card (Diffs C) := by
  have h1 : card (Occ C) = (Enum.all : List (Fin 9 × Fin 9)).countP
      (fun q => decide (Sums C q.1) || decide (Diffs C q.2)) := by
    rw [← sum_diff_perm.countP_eq, List.countP_map]
    unfold card
    congr 1
    funext q
    simp [occ_iff]
  have h2 := countP_cross (fun c => decide (Sums C c)) (fun c => decide (Diffs C c))
    (Enum.all : List (Fin 9)) (Enum.all : List (Fin 9))
  have h3 : (Enum.all : List (Fin 9)).length = 9 := rfl
  rw [h3] at h2
  have h4 : (Enum.all : List (Fin 9)).countP (fun c => decide (Sums C c)) = card (Sums C) := rfl
  have h5 : (Enum.all : List (Fin 9)).countP (fun c => decide (Diffs C c)) = card (Diffs C) := rfl
  rw [h1]
  rw [h4, h5] at h2
  exact h2.trans (by rw [Nat.mul_comm (card (Sums C)) 9])

/-- k：九個運裡有幾個運是一順一逆 -/
def k (n : Shan) : Nat := card fun r => shanDir n r ≠ xiangDir n r

/-- 下卦：一順一逆的 k 個運給 k 種不同的和，其餘各運只給一種差 -/
theorem xia_sigma_delta : ∀ n, card (Sums (xia n)) = k n ∧ card (Diffs (xia n)) = 1 := by
  decide +kernel

/-- **8k + 9 公式**：下卦每一山出現的組合數 -/
theorem xia_8k9 (n : Shan) : card (Occ (xia n)) = 8 * k n + 9 := by
  have h := occ_formula (xia n)
  rw [(xia_sigma_delta n).1, (xia_sigma_delta n).2] at h
  omega

/-- 子午一線（坎、離兩宮）六山 k = 8，其餘十八山 k = 4 -/
theorem k_values : ∀ n, k n = if gong n = 1 ∨ gong n = 0 then 8 else 4 := by decide +kernel

/-- 所以是 73 或 41（滿分 81） -/
theorem xia_73_41 (n : Shan) :
    card (Occ (xia n)) = if gong n = 1 ∨ gong n = 0 then 73 else 41 := by
  rw [xia_8k9, k_values]; split <;> rfl

/-! ## 5. 立方體：合十就是錯卦 -/

/-- XOR；`xo v 7` 是三爻全變，也就是錯卦（換到對角頂點） -/
def xo (a b : Fin 8) : Fin 8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- 第 i 爻（0 = 初、1 = 二、2 = 三） -/
def yao (v : Fin 8) (i : Fin 3) : Nat := v.val / 2 ^ (2 - i.val) % 2

/-- 先天卦配洛書數：坤 1、艮 6、坎 7、巽 2、震 8、離 3、兌 4、乾 9（記作 0） -/
def N : Fin 8 → Fin 9
  | 0 => 1 | 1 => 6 | 2 => 7 | 3 => 2 | 4 => 8 | 5 => 3 | 6 => 4 | 7 => 0

/-- 八卦恰好占滿 5 以外的八個星數 -/
theorem N_range : (∀ v w, N v = N w → v = w) ∧ ∀ a, a ≠ 5 ↔ ∃ v, N v = a := by decide

/-- 錯卦把 N 變成 10 − N，也就是飛星的合十 -/
theorem N_cuo : ∀ v, N (xo v 7) = 10 - N v ∧ N (xo v 7) = act heshi (N v) := by decide

/-- 三條爻軸的換法 (a, d)：第 i 軸 ↦ a ± i -/
abbrev Ax := Fin 3 × Bool
def axAct (s : Ax) (i : Fin 3) : Fin 3 := if s.2 then s.1 + i else s.1 - i
def axMul (s t : Ax) : Ax := (if s.2 then s.1 + t.1 else s.1 - t.1, s.2 == t.2)

/-- 這六個就是三件東西的全部換法，乘法是接連做：所以 Ax 是 S₃ -/
theorem ax_is_S3 : (Enum.all : List Ax).length = 6 ∧
    (∀ s t i, axAct (axMul s t) i = axAct s (axAct t i)) ∧
    (∀ s t : Ax, (∀ i, axAct s i = axAct t i) → s = t) ∧
    (∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ s : Ax, axAct s 0 = a ∧ axAct s 1 = b ∧ axAct s 2 = c) := by decide +kernel

/-- 第 i 爻單獨為陽的卦：初 4、二 2、三 1 -/
def unit (i : Fin 3) : Fin 8 := ⟨2 ^ (2 - i.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- 依 s 搬動三爻 -/
def permYao (s : Ax) (v : Fin 8) : Fin 8 :=
  let g := fun i => if yao v i = 1 then unit (axAct s i) else 0
  xo (g 0) (xo (g 1) (g 2))

/-- 立方體的對稱：(換軸, 再翻哪幾爻) -/
abbrev Cub := Ax × Fin 8
def cact (g : Cub) (v : Fin 8) : Fin 8 := xo g.2 (permYao g.1 v)
def cmul (g h : Cub) : Cub := (axMul g.1 h.1, xo g.2 (permYao g.1 h.2))
def cone : Cub := ((0, true), 0)
/-- 錯卦 = 中心反演 -/
def cuo : Cub := ((0, true), 7)

/-- 乘法就是「先做 h 再做 g」 -/
theorem cact_mul (g h : Cub) (v : Fin 8) : cact (cmul g h) v = cact g (cact h v) := by
  have A : ∀ a b c, xo (xo a b) c = xo a (xo b c) := by decide +kernel
  have B : ∀ s a b, permYao s (xo a b) = xo (permYao s a) (permYao s b) := by decide +kernel
  have C : ∀ s t v, permYao (axMul s t) v = permYao s (permYao t v) := by decide +kernel
  show xo (xo _ _) _ = xo _ (permYao _ (xo _ _))
  rw [A, B]
  exact congrArg _ (congrArg _ (C _ _ _))
theorem cact_faithful : ∀ g h : Cub, (∀ v, cact g v = cact h v) → g = h := by decide +kernel
theorem cub_card : (Enum.all : List Cub).length = 48 := by decide
theorem cact_one_cuo : (∀ v, cact cone v = v) ∧ ∀ v, cact cuo v = xo v 7 := by decide

/-- 只差一爻 = 立方體上相鄰 -/
def Adj (v w : Fin 8) : Prop := ∃ i, xo v w = unit i
instance (v w) : Decidable (Adj v w) := inferInstanceAs (Decidable (∃ i, xo v w = unit i))

/-- 立方體的對稱：八個頂點的一對一搬動，相鄰的仍然相鄰 -/
def IsCubeSym (f : Fin 8 → Fin 8) : Prop :=
  (∀ v w, f v = f w → v = w) ∧ ∀ v w, Adj v w → Adj (f v) (f w)

theorem cub_sym : ∀ g : Cub, (∀ v w, cact g v = cact g w → v = w) ∧
    ∀ v w, Adj v w → Adj (cact g v) (cact g w) := by decide +kernel

/-- 上面 48 個恰好就是立方體的全部對稱（f 是任意函數） -/
theorem cube_syms (f : Fin 8 → Fin 8) : IsCubeSym f ↔ ∃ g : Cub, ∀ v, cact g v = f v := by
  constructor
  · intro ⟨hi, ha⟩
    -- 一個頂點和它的三個鄰居決定整個對稱
    have C : ∀ a b, Adj a b → ∀ c, Adj a c → b ≠ c → ∀ d, Adj a d → b ≠ d → c ≠ d →
        ∃ g : Cub, cact g 0 = a ∧ cact g 1 = b ∧ cact g 2 = c ∧ cact g 4 = d := by
      decide +kernel
    -- 正方形的第四個角是唯一的
    have Q : ∀ a b, Adj a b → ∀ c, Adj a c → b ≠ c → ∀ x, Adj b x → Adj c x → x ≠ a →
        ∀ y, Adj b y → Adj c y → y ≠ a → x = y := by decide +kernel
    have ne : ∀ {v w}, v ≠ w → f v ≠ f w := fun h e => h (hi _ _ e)
    obtain ⟨g, g0, g1, g2, g4⟩ := C (f 0) (f 1) (ha _ _ (by decide)) (f 2) (ha _ _ (by decide))
      (ne (by decide)) (f 4) (ha _ _ (by decide)) (ne (by decide)) (ne (by decide))
    obtain ⟨ci, ca⟩ := cub_sym g
    have cn : ∀ {v w}, v ≠ w → cact g v ≠ cact g w := fun h e => h (ci _ _ e)
    -- o 的兩個鄰居 b、c 已經對上，則對角 x 也對上
    have K : ∀ o b c x : Fin 8, Adj o b → Adj o c → b ≠ c → Adj b x → Adj c x → x ≠ o →
        cact g o = f o → cact g b = f b → cact g c = f c → cact g x = f x := by
      intro o b c x h1 h2 h3 h4 h5 h6 eo eb ec
      exact Q (f o) (f b) (ha _ _ h1) (f c) (ha _ _ h2) (ne h3) _ (eb ▸ ca _ _ h4)
        (ec ▸ ca _ _ h5) (eo ▸ cn h6) _ (ha _ _ h4) (ha _ _ h5) (ne h6)
    have g3 := K 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      g0 g1 g2
    have g5 := K 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      g0 g1 g4
    have g6 := K 0 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      g0 g2 g4
    have g7 := K 1 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      g1 g3 g5
    exact ⟨g, fun v => match v with
      | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | 4 => g4 | 5 => g5 | 6 => g6 | 7 => g7⟩
  · intro ⟨g, hg⟩
    have e : cact g = f := funext hg
    exact e ▸ cub_sym g

/-- **在這套編號下，飛法和立方體對稱共有的動作只有「不動」和「合十 = 錯卦」** -/
theorem shared_only_two : ∀ (x : Mv) (g : Cub),
    (∀ v, act x (N v) = N (cact g v)) ↔ (x = one ∧ g = cone) ∨ (x = heshi ∧ g = cuo) := by
  decide +kernel

/-! ## 6. 順飛一步放不進立方體 -/

def cpw (g : Cub) : Nat → Cub
  | 0 => cone
  | n + 1 => cmul (cpw g n) g

/-- g 恰好做 n 次才第一次回到原位 -/
def HasOrder (g : Cub) (n : Nat) : Prop :=
  cpw g n = cone ∧ ∀ m ∈ List.range n, 0 < m → cpw g m ≠ cone
instance (g n) : Decidable (HasOrder g n) := inferInstanceAs (Decidable (_ ∧ _))
/-- 立方體對稱的階（幾次回到原位）只有 1、2、3、4、6，而且都出現；沒有 9 -/
theorem cub_orders : (∀ g : Cub, ∃ n ∈ [1, 2, 3, 4, 6], HasOrder g n) ∧
    (∀ n ∈ [1, 2, 3, 4, 6], ∃ g : Cub, HasOrder g n) := by decide +kernel

/-- 每個頂點的循環長度也只有 1、2、3、4、6 -/
theorem cub_cycles : ∀ (g : Cub) (v : Fin 8), ∃ n ∈ [1, 2, 3, 4, 6], cact (cpw g n) v = v ∧
    ∀ m ∈ List.range n, 0 < m → cact (cpw g m) v ≠ v := by decide +kernel

/-- 做 9 次回原位的立方體對稱，其實 3 次就回原位 -/
theorem cub_nine : ∀ g : Cub, cpw g 9 = cone → cpw g 3 = cone := by decide +kernel

/-- 保持「接連做」的對應（同態） -/
def IsHom (φ : Mv → Cub) : Prop := ∀ x y, φ (x ⬝ y) = cmul (φ x) (φ y)

theorem hom_one {φ : Mv → Cub} (h : IsHom φ) : φ one = cone := by
  have K : ∀ g : Cub, g = cmul g g → g = cone := by decide +kernel
  exact K _ (h one one)
theorem hom_pw {φ : Mv → Cub} (h : IsHom φ) (x : Mv) : ∀ n, φ (pw x n) = cpw (φ x) n
  | 0 => hom_one h
  | n + 1 => by rw [pw, h, hom_pw h x n, cpw]

/-- **任何**保持接連做的對應，順飛一步的像做 3 次就回原位；加 3 一定被壓成不動 -/
theorem step_cubed {φ : Mv → Cub} (h : IsHom φ) :
    cpw (φ step) 3 = cone ∧ φ (3, true) = cone := by
  have h9 : cpw (φ step) 9 = cone := by
    rw [← hom_pw h, show pw step 9 = one by decide]; exact hom_one h
  have h3 := cub_nine _ h9
  exact ⟨h3, by rw [show ((3, true) : Mv) = pw step 3 by decide, hom_pw h]; exact h3⟩

/-- 所以飛法群不能原封不動放進立方體 -/
theorem no_embedding {φ : Mv → Cub} (h : IsHom φ) : ¬ ∀ x y, φ x = φ y → x = y := fun hi =>
  absurd (hi _ _ ((step_cubed h).2.trans (hom_one h).symm)) (by decide)

/-- 陽爻個數的奇偶 -/
def evenYao (v : Fin 8) : Bool := (yao v 0 + yao v 1 + yao v 2) % 2 == 0
/-- 保持左右手方向（旋轉，行列式 +1） -/
def isRot (g : Cub) : Bool := g.1.2 == evenYao g.2

/-- 三爻輪換 P（和 `CubeS4.P` 同一張表） -/
def P : Cub := ((2, true), 0)
theorem P_table : (Enum.all : List (Fin 8)).map (cact P) = [0, 2, 4, 6, 1, 3, 5, 7] := by decide

/-- 做 3 次回原位又不是不動的，都是繞體對角線的 120 度旋轉：恰好固定一對錯卦；
    若那條軸是乾坤，就是 P 或 P 做兩次 -/
theorem order_three : ∀ g : Cub, g ≠ cone → cpw g 3 = cone →
    isRot g = true ∧ (∃ v, ∀ w, cact g w = w ↔ w = v ∨ w = xo v 7) ∧
    (cact g 7 = 7 → g = P ∨ g = cmul P P) := by decide +kernel

/-! ## 7. S₃ 影子 -/

/-- 星數屬於哪一組：除以 3 的餘數（1 = 147、2 = 258、0 = 369） -/
def cls (x : Fin 9) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
/-- 飛法壓成對三組的搬動 -/
def shadow (x : Mv) : Ax := (if x.2 then cls x.1 else cls (x.1 + 1), x.2)

/-- 每一種飛法都把整組搬到整組 -/
theorem shadow_act : ∀ x p, cls (act x p) = axAct (shadow x) (cls p) := by decide +kernel
/-- 壓縮保持接連做、六種都打得到，而且被壓成不動的恰好是 {不動, 加 3, 加 6}：
    D₉ ÷ {不動, 加 3, 加 6} ≅ S₃ -/
theorem shadow_S3 : (∀ x y, shadow (x ⬝ y) = axMul (shadow x) (shadow y)) ∧
    (∀ s : Ax, ∃ x, shadow x = s) ∧
    (∀ x, shadow x = (0, true) ↔ x = one ∨ x = (3, true) ∨ x = (6, true)) := by decide +kernel
/-- 兩個飛法的影子相同，恰好是它們相差加 0、3、6 -/
theorem shadow_fiber : ∀ x y, shadow x = shadow y ↔
    ∃ z, (z = one ∨ z = (3, true) ∨ z = (6, true)) ∧ y = x ⬝ z := by decide +kernel

/-- 立方體這邊，忘掉每條軸的正負，也得到全部六種換軸 -/
theorem cube_S3 : (∀ g h : Cub, (cmul g h).1 = axMul g.1 h.1) ∧ ∀ s : Ax, ∃ g : Cub, g.1 = s := by
  decide +kernel

/-- SU(3) 根系 A₂：沿根 e_i − e_j 的反射 x ↦ x − ⟨x, α⟩ α -/
def refl (i j : Fin 3) (x : Fin 3 → Int) (m : Fin 3) : Int :=
  x m - (x i - x j) * ((if m = i then 1 else 0) - (if m = j then 1 else 0))
def swap (i j m : Fin 3) : Fin 3 := if m = i then j else if m = j then i else m
/-- 每個反射就是對調兩個座標 -/
theorem refl_swap (i j : Fin 3) (h : i ≠ j) (x : Fin 3 → Int) (m : Fin 3) :
    refl i j x m = x (swap i j m) := by
  unfold refl swap
  by_cases h1 : m = i
  · subst h1; simp [h]; omega
  · by_cases h2 : m = j
    · subst h2; simp [h1]; omega
    · simp [h1, h2]
/-- 對調生成全部六種換法，所以 A₂ 的 Weyl 群也是同一個 S₃ -/
theorem swaps_generate : (∀ i j : Fin 3, i ≠ j → ∃ s : Ax, ∀ m, axAct s m = swap i j m) ∧
    (∀ s : Ax, ∃ i j k l : Fin 3, i ≠ j ∧ k ≠ l ∧
      ((∀ m, axAct s m = swap i j m) ∨ ∀ m, axAct s m = swap i j (swap k l m))) := by
  decide +kernel

/-! ## 8. 兩條連結不能同時成立 -/

/-- 先合十、順飛一步、再合十 = 逆著走一步；錯卦則和立方體的任何對稱都可交換 -/
theorem conj_facts : heshi ⬝ step ⬝ heshi = inv step ∧ ∀ g : Cub, cmul cuo g = cmul g cuo := by
  decide +kernel

/-- **保留「合十 = 錯卦」，飛行就全部消失**：順飛都變不動，逆飛都變錯卦 -/
theorem keep_heshi {φ : Mv → Cub} (h : IsHom φ) (hc : φ heshi = cuo) :
    ∀ u, φ (u, true) = cone ∧ φ (u, false) = cuo := by
  -- 順飛一步的像 t 滿足 錯·t·錯·t = 1，又做 3 次回原位，所以 t = 1
  have K : ∀ t : Cub, cmul (cmul (cmul cuo t) cuo) t = cone → cpw t 3 = cone → t = cone := by
    decide +kernel
  have hs : φ step = cone := by
    refine K _ ?_ (step_cubed h).1
    rw [← hc, ← h, ← h, ← h, show heshi ⬝ step ⬝ heshi ⬝ step = one by decide]
    exact hom_one h
  have P1 : ∀ n, cpw cone n = cone := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [cpw, ih]; decide
  have hu : ∀ u : Fin 9, φ (u, true) = cone := by
    intro u
    have e : ∀ u : Fin 9, ((u, true) : Mv) = pw step u.val := by decide
    rw [e, hom_pw h, hs, P1]
  refine fun u => ⟨hu u, ?_⟩
  have e : ∀ u : Fin 9, ((u, false) : Mv) = (u, true) ⬝ heshi := by decide
  rw [e, h, hu, hc]; decide

/-- **保留影子（順飛一步不消失），合十就不是錯卦**，而且它的換軸部分一定是對調兩條軸 -/
theorem keep_shadow {φ : Mv → Cub} (h : IsHom φ) (hs : φ step ≠ cone) :
    φ heshi ≠ cuo ∧ (φ heshi).1.2 = false := by
  refine ⟨fun hc => hs ((keep_heshi h hc 1).1), ?_⟩
  have K : ∀ c t : Cub, t ≠ cone → cpw t 3 = cone → cmul c c = cone →
      cmul (cmul (cmul c t) c) t = cone → c.1.2 = false := by decide +kernel
  refine K _ _ hs (step_cubed h).1 ?_ ?_
  · rw [← h, show heshi ⬝ heshi = one by decide]; exact hom_one h
  · rw [← h, ← h, ← h, show heshi ⬝ step ⬝ heshi ⬝ step = one by decide]; exact hom_one h
/-- 換軸部分的 `false` 就是「固定一條軸、對調另外兩條」 -/
theorem ax_false : ∀ s : Ax, s.2 = false ↔ ∃ i j, i ≠ j ∧ ∀ m, axAct s m = swap i j m := by
  decide +kernel

/-- 兩條連結各自都做得到，所以不相容不是因為其中一條本來就不存在 -/
theorem each_link_exists :
    (∃ φ, IsHom φ ∧ φ heshi = cuo) ∧ (∃ φ, IsHom φ ∧ φ step = cmul P P ∧ ∀ x, (φ x).1 = shadow x) :=
  ⟨⟨fun x => if x.2 then cone else cuo, by unfold IsHom; decide +kernel, by decide⟩,
   ⟨fun x => (shadow x, 0), by unfold IsHom; decide +kernel, by decide, fun _ => rfl⟩⟩

/-! ## 10. 替卦 -/

/-- 替星口訣：子癸並甲申貪狼 1；壬卯乙未坤巨門 2；乾亥辰巽巳連戌武曲 6；
    酉辛丑艮丙破軍 7；寅午庚丁右弼 9（記作 0） -/
def tixing : Shan → Fin 9
  | zi | gui | jia | shen => 1
  | ren | mao | yi | wei | kun => 2
  | qian | hai | chen | xun | si | xu => 6
  | you | xin | chou | gen | bing => 7
  | yin | wu | geng | ding => 0

/-- 換星 τ：星 a 在本宮、元龍 e 的那一山的替星；5 沒有山，不替。
    這裡寫成表，`tau_spec` 證明它和口訣一致 -/
def tau : Fin 3 → Fin 9 → Fin 9
  | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 6 | 0, 5 => 5
  | 0, 6 => 6 | 0, 7 => 0 | 0, 8 => 7 | 0, 0 => 7
  | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 6 | 1, 5 => 5
  | 1, 6 => 6 | 1, 7 => 7 | 1, 8 => 7 | 1, 0 => 0
  | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 6 | 2, 5 => 5
  | 2, 6 => 6 | 2, 7 => 7 | 2, 8 => 0 | 2, 0 => 0

/-- 每一山換出來的星都照口訣，而且只有 5 換成 5 -/
theorem tau_spec : (∀ n, tau (yuan n) (gong n) = tixing n) ∧ (∀ e, tau e 5 = 5) ∧
    ∀ e a, tau e a = 5 ↔ a = 5 := by decide +kernel

/-- 替卦盤：入中的星換過，順逆照下卦 -/
def tigua (n : Shan) (r : Fin 9) : Mv2 :=
  (board (tau (yuan n) (shanStar n r)) (shanDir n r),
   board (tau (yuan n) (xiangStar n r)) (xiangDir n r))

/-- 核對例：八運子山午向，山星 4 換成 6、向星 3 換成 2 -/
theorem example_zi_8 : shanStar zi 8 = 4 ∧ xiangStar zi 8 = 3 ∧
    act (tigua zi 8).1 5 = 6 ∧ act (tigua zi 8).2 5 = 2 := by decide

/-- 真正換掉的是 13 山：壬丑艮寅甲卯乙辰巽巳丙申庚 -/
theorem changed_13 : (Enum.all : List Shan).filter (fun n => tixing n != gong n) =
    [ren, chou, gen, yin, jia, mao, yi, chen, xun, si, bing, shen, geng] := by decide

/-- 每個元龍的 τ，像都恰好是 {1, 2, 5, 6, 7, 9}；所以 3、4、8 永遠不會入中 -/
theorem tau_image : ∀ e a, (∃ b, tau e b = a) ↔ a ∈ [1, 2, 5, 6, 7, (9 : Fin 9)] := by
  decide +kernel
theorem never_348 : ∀ n r, ∀ a ∈ [3, 4, (8 : Fin 9)],
    act (tigua n r).1 5 ≠ a ∧ act (tigua n r).2 5 ≠ a := by decide +kernel

/-- 有兩顆星被換成同一顆，無法倒推 -/
theorem tau_not_injective : ∀ e, ∃ a b, a ≠ b ∧ tau e a = tau e b := by decide +kernel
/-- 所以 τ 不是飛法群裡的任何動作 -/
theorem tau_not_move : ∀ e (x : Mv), ¬ ∀ a, tau e a = act x a := by decide +kernel
/-- τ 也不對應立方體的任何對稱 -/
theorem tau_not_cube : ∀ e (g : Cub), ¬ ∀ v, tau e (N v) = N (cact g v) := by decide +kernel
/-- τ 不保持 147、258、369 三組 -/
theorem tau_breaks_classes : ∀ e, ∃ a b, cls a = cls b ∧ cls (tau e a) ≠ cls (tau e b) := by
  decide +kernel
/-- 換星後仍合十的對（5 除外）：地元 3-7；天元 1-9；人元 1-9、2-8 -/
theorem tau_heshi : ∀ a, a ≠ 5 →
    (tau 0 (10 - a) = 10 - tau 0 a ↔ a ∈ [3, (7 : Fin 9)]) ∧
    (tau 1 (10 - a) = 10 - tau 1 a ↔ a ∈ [1, (9 : Fin 9)]) ∧
    (tau 2 (10 - a) = 10 - tau 2 a ↔ a ∈ [1, 9, 2, (8 : Fin 9)]) := by decide +kernel

/-! ### 216 張替卦盤 -/

/-- 下卦的兩條恆等式都不再成立：同一運的 a + b 會隨坐山改變，同一坐山的 a − b 會隨運改變 -/
theorem ti_breaks_identities :
    (∃ m n r, act (tigua m r).1 5 + act (tigua m r).2 5 ≠
      act (tigua n r).1 5 + act (tigua n r).2 5) ∧
    (∃ n q r, act (tigua n q).1 5 - act (tigua n q).2 5 ≠
      act (tigua n r).1 5 - act (tigua n r).2 5) := by decide +kernel

def InTi (x : Mv2) : Prop := ∃ n r, tigua n r = x
instance : DecidablePred InTi := fun x => inferInstanceAs (Decidable (∃ n r, tigua n r = x))

/-- 替卦盤的位元表；`isTi_iff` 證明它恰好就是替卦盤 -/
def isTi : Mv2 → Bool := look 0x6e5733800e6763a00000763b9dc00763a91800003b9d8ec003b9d46400000dcaa65001cc8c74
theorem isTi_iff (x : Mv2) : InTi x ↔ isTi x = true := by
  constructor
  · have h : ∀ n r, isTi (tigua n r) = true := by decide +kernel
    intro ⟨n, r, e⟩; exact e ▸ h n r
  · have h : ∀ x : Mv2, isTi x = true → InTi x := by decide +kernel
    exact h x

/-- 不同的組合從 144 種減到 114 種 -/
theorem ti_114 : card InTi = 114 := by
  have h : (Enum.all : List Mv2).countP isTi = 114 := by decide +kernel
  rw [← h]; unfold card; congr 1; funext x
  have := isTi_iff x
  cases e : isTi x <;> simp_all
/-- 仍然沒有「不動」：只有 5 會換成 5，所以理由和下卦相同 -/
theorem ti_no_one : ¬ InTi one2 := by
  intro ⟨n, r, h⟩
  have z : ∀ a : Fin 9, a - 5 = 0 → a = 5 := by decide
  have key : ∀ s r : Fin 9, r + s - 5 = 5 → r + (10 - s) - 5 = 5 → s = 5 := by decide +kernel
  exact shan_param.2.1 n (key _ r
    ((tau_spec.2.2 _ _).1 (z _ (congrArg (fun x : Mv2 => x.1.1) h)))
    ((tau_spec.2.2 _ _).1 (z _ (congrArg (fun x : Mv2 => x.2.1) h))))
/-- 仍然不封閉 -/
theorem ti_not_closed : ¬ ∀ x y, InTi x → InTi y → InTi (x ⊗ y) := by
  intro h
  exact absurd ((isTi_iff _).1 (h _ _ ⟨ren, 1, rfl⟩ ⟨ren, 1, rfl⟩)) (by decide)

/-- 替卦盤也生成整個 D₉ × D₉ -/
theorem ti_generates : ∀ x, Gen InTi x := by
  refine gen_all ?_ ?_ ?_ ?_
  · rw [show ((step, one) : Mv2) = tigua ren 2 ⊗ tigua chou 7 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)
  · rw [show ((heshi, one) : Mv2) = tigua ren 3 ⊗ tigua chou 6 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)
  · rw [show ((one, step) : Mv2) = tigua ren 2 ⊗ tigua chen 4 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)
  · rw [show ((one, heshi) : Mv2) = tigua ren 2 ⊗ tigua yi 4 by decide]
    exact .mul (.base ⟨_, _, rfl⟩) (.base ⟨_, _, rfl⟩)

/-- 每山的 (σ, δ) -/
def sd : Shan → Nat × Nat
  | ren | zi | gui | bing | wu | ding => (6, 1)
  | jia | chen | si | geng | xu | hai => (3, 5)
  | yin | xun | shen | qian => (4, 4)
  | chou | gen | yi | wei | kun | xin => (4, 3)
  | mao | you => (3, 3)
theorem ti_sigma_delta : ∀ n, card (Sums (tigua n)) = (sd n).1 ∧ card (Diffs (tigua n)) = (sd n).2 := by
  decide +kernel

/-- 替卦每山的組合數 = 9σ + 9δ − σδ，數值是 57、57、56、51、45 -/
theorem ti_counts (n : Shan) :
    card (Occ (tigua n)) = 9 * (sd n).1 + 9 * (sd n).2 - (sd n).1 * (sd n).2 ∧
    card (Occ (tigua n)) = match n with
      | ren | zi | gui | bing | wu | ding => 57
      | jia | chen | si | geng | xu | hai => 57
      | yin | xun | shen | qian => 56
      | chou | gen | yi | wei | kun | xin => 51
      | mao | you => 45 := by
  have h := occ_formula (tigua n)
  rw [(ti_sigma_delta n).1, (ti_sigma_delta n).2] at h
  have e : card (Occ (tigua n)) = 9 * (sd n).1 + 9 * (sd n).2 - (sd n).1 * (sd n).2 := by omega
  refine ⟨e, e.trans ?_⟩
  cases n <;> rfl

/-- 216 張裡：56 張和下卦完全相同，112 張只換一盤，48 張兩盤都換 -/
theorem ti_vs_xia :
    card (fun x : Shan × Fin 9 => tigua x.1 x.2 = xia x.1 x.2) = 56 ∧
    card (fun x : Shan × Fin 9 => ((tigua x.1 x.2).1 = (xia x.1 x.2).1) ≠
      ((tigua x.1 x.2).2 = (xia x.1 x.2).2)) = 112 ∧
    card (fun x : Shan × Fin 9 => (tigua x.1 x.2).1 ≠ (xia x.1 x.2).1 ∧
      (tigua x.1 x.2).2 ≠ (xia x.1 x.2).2) = 48 := by decide +kernel

/-! ### 四種格局：當運的山星、向星落在坐山還是向首 -/

/-- 山盤（向盤）裡，當運的星 r 落在 p 宮 -/
def At (x : Mv) (r p : Fin 9) : Prop := act x p = r
instance (x r p) : Decidable (At x r p) := inferInstanceAs (Decidable (act x p = r))

/-- 旺山旺向：山星到山、向星到向 -/
def Wang (c : Mv2) (s r : Fin 9) : Prop := At c.1 r s ∧ At c.2 r (10 - s)
/-- 上山下水：山星到向、向星到山 -/
def Shui (c : Mv2) (s r : Fin 9) : Prop := At c.1 r (10 - s) ∧ At c.2 r s
/-- 雙星到向 -/
def SXiang (c : Mv2) (s r : Fin 9) : Prop := At c.1 r (10 - s) ∧ At c.2 r (10 - s)
/-- 雙星到山 -/
def SShan (c : Mv2) (s r : Fin 9) : Prop := At c.1 r s ∧ At c.2 r s
instance (c s r) : Decidable (Wang c s r) := inferInstanceAs (Decidable (_ ∧ _))
instance (c s r) : Decidable (Shui c s r) := inferInstanceAs (Decidable (_ ∧ _))
instance (c s r) : Decidable (SXiang c s r) := inferInstanceAs (Decidable (_ ∧ _))
instance (c s r) : Decidable (SShan c s r) := inferInstanceAs (Decidable (_ ∧ _))

/-- 某種排法 C 的 216 張盤裡，格局 Q 有幾張 -/
def cnt (C : Shan → Fin 9 → Mv2) (Q : Mv2 → Fin 9 → Fin 9 → Prop)
    [∀ c s r, Decidable (Q c s r)] : Nat :=
  card fun x : Shan × Fin 9 => Q (C x.1 x.2) (gong x.1) x.2
/-- 四種都不是 -/
def Other (c : Mv2) (s r : Fin 9) : Prop :=
  ¬ Wang c s r ∧ ¬ Shui c s r ∧ ¬ SXiang c s r ∧ ¬ SShan c s r
instance (c s r) : Decidable (Other c s r) := inferInstanceAs (Decidable (_ ∧ _))

/-- 下卦：48、48、60、60，每張盤必屬其中一種 -/
theorem xia_patterns : (cnt xia Wang, cnt xia Shui, cnt xia SXiang, cnt xia SShan, cnt xia Other) =
    (48, 48, 60, 60, 0) := by decide +kernel
/-- 替卦：34、6、17、17，其餘 142 張四種都不是 -/
theorem ti_patterns :
    (cnt tigua Wang, cnt tigua Shui, cnt tigua SXiang, cnt tigua SShan, cnt tigua Other) =
    (34, 6, 17, 17, 142) := by decide +kernel
/-- 下卦的 48 張旺山旺向，改用替卦只保留 24 張；替卦另外多出 10 張 -/
theorem wang_kept :
    card (fun x : Shan × Fin 9 => Wang (xia x.1 x.2) (gong x.1) x.2 ∧
      Wang (tigua x.1 x.2) (gong x.1) x.2) = 24 ∧
    card (fun x : Shan × Fin 9 => ¬ Wang (xia x.1 x.2) (gong x.1) x.2 ∧
      Wang (tigua x.1 x.2) (gong x.1) x.2) = 10 := by decide +kernel

end CubeToSU3.FlyingStar

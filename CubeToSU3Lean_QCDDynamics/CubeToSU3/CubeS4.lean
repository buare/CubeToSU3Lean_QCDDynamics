/-!
# 立方體的旋轉反射子群 ⟨P, X⟩ ≅ A₄、⟨P, X, T⟩ ≅ S₄（具體同構）

補 PREREGISTRATION_TM1.md §6 第 4 點「12 階、階分布 1 + 3 + 8 的群是 A₄」尚未形式化，
以及 S4_CHECK.md 的 ⟨P, X, T⟩ ≅ S₄。這裡不走群的分類，而是直接給出同構：
群作用在四條體對角線（四組錯卦：坤乾、艮兌、坎離、巽震）上，
⟨P, X⟩ 一對一地打到四個字母的 12 個偶置換，⟨P, X, T⟩ 一對一地打到全部 24 個置換。

只用 Lean 核心，可單獨編譯，全部用 `decide`。

## 編號
三爻卦是 `Fin 8`，bit2 = 初爻 = x、bit1 = 二爻 = y、bit0 = 三爻 = z（陽 = 1）。
群元素寫成「八個頂點各送到哪裡」的長度 8 的表。

- P：`Cube.lean` 的循環矩陣，座標 (x, y, z) ↦ (y, z, x)
  （S4_CHECK.md 依文字重建的是 (x, y, z) ↦ (z, x, y)，即 P⁻¹；生成的子群相同）
- X = diag(1, −1, −1)：翻二、三爻（XOR 3）
- T：對換第 2、3 座標（二爻 ↔ 三爻）
-/

namespace CubeToSU3.CubeS4

def f8 (n : Nat) : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
def f4 (n : Nat) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

/-- 群元素作用在頂點上 -/
def ap (g : List (Fin 8)) (v : Fin 8) : Fin 8 := g.getD v.val 0

/-- 合成 g ∘ h（先 h 後 g） -/
def comp (g h : List (Fin 8)) : List (Fin 8) := (List.range 8).map (fun v => ap g (ap h (f8 v)))

def idG : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
def P : List (Fin 8) := [0, 2, 4, 6, 1, 3, 5, 7]
def X : List (Fin 8) := [3, 2, 1, 0, 7, 6, 5, 4]
def T : List (Fin 8) := [0, 2, 1, 3, 4, 6, 5, 7]
/-- 中心反演 −I（全翻 = 取錯卦） -/
def negI : List (Fin 8) := [7, 6, 5, 4, 3, 2, 1, 0]

/-- 三個生成元就是它們的定義：P 循環座標、X 翻二三爻、T 對換二三爻 -/
def bitv (v : Fin 8) (k : Nat) : Nat := v.val / 2 ^ k % 2

theorem P_def : ∀ v : Fin 8, bitv (ap P v) 2 = bitv v 1 ∧ bitv (ap P v) 1 = bitv v 0 ∧
    bitv (ap P v) 0 = bitv v 2 := by decide
theorem X_def : ∀ v : Fin 8, bitv (ap X v) 2 = bitv v 2 ∧ bitv (ap X v) 1 = 1 - bitv v 1 ∧
    bitv (ap X v) 0 = 1 - bitv v 0 := by decide
theorem T_def : ∀ v : Fin 8, bitv (ap T v) 2 = bitv v 2 ∧ bitv (ap T v) 1 = bitv v 0 ∧
    bitv (ap T v) 0 = bitv v 1 := by decide

/-! ## 1. 兩個群的元素表（由廣度優先搜尋產生，下面逐條驗證） -/

def GA : List (List (Fin 8)) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
   [0, 2, 4, 6, 1, 3, 5, 7],
   [3, 2, 1, 0, 7, 6, 5, 4],
   [0, 4, 1, 5, 2, 6, 3, 7],
   [6, 4, 2, 0, 7, 5, 3, 1],
   [3, 1, 7, 5, 2, 0, 6, 4],
   [5, 1, 4, 0, 7, 3, 6, 2],
   [6, 2, 7, 3, 4, 0, 5, 1],
   [3, 7, 2, 6, 1, 5, 0, 4],
   [5, 7, 1, 3, 4, 6, 0, 2],
   [5, 4, 7, 6, 1, 0, 3, 2],
   [6, 7, 4, 5, 2, 3, 0, 1]]

def wordsA : List String := ["", "P", "X", "PP", "PX", "XP", "PPX", "PXP", "XPP", "XPX", "PPXP", "PXPP"]

def G24 : List (List (Fin 8)) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
   [0, 2, 4, 6, 1, 3, 5, 7],
   [3, 2, 1, 0, 7, 6, 5, 4],
   [0, 2, 1, 3, 4, 6, 5, 7],
   [0, 4, 1, 5, 2, 6, 3, 7],
   [6, 4, 2, 0, 7, 5, 3, 1],
   [0, 4, 2, 6, 1, 5, 3, 7],
   [3, 1, 7, 5, 2, 0, 6, 4],
   [3, 1, 2, 0, 7, 5, 6, 4],
   [0, 1, 4, 5, 2, 3, 6, 7],
   [5, 1, 4, 0, 7, 3, 6, 2],
   [6, 2, 7, 3, 4, 0, 5, 1],
   [6, 2, 4, 0, 7, 3, 5, 1],
   [3, 7, 2, 6, 1, 5, 0, 4],
   [5, 7, 1, 3, 4, 6, 0, 2],
   [3, 7, 1, 5, 2, 6, 0, 4],
   [3, 2, 7, 6, 1, 0, 5, 4],
   [5, 4, 1, 0, 7, 6, 3, 2],
   [5, 4, 7, 6, 1, 0, 3, 2],
   [6, 7, 4, 5, 2, 3, 0, 1],
   [6, 7, 2, 3, 4, 5, 0, 1],
   [6, 4, 7, 5, 2, 0, 3, 1],
   [5, 1, 7, 3, 4, 0, 6, 2],
   [5, 7, 4, 6, 1, 3, 0, 2]]

def words24 : List String := ["", "P", "X", "T", "PP", "PX", "PT", "XP", "XT", "TP", "PPX", "PXP", "PXT", "XPP", "XPX", "XPT", "XTP", "TPX", "PPXP", "PXPP", "PXPT", "PXTP", "XPXT", "PPXPT"]

def allPerm4 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

def evenPerm4 : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 2, 0], [2, 0, 1, 3], [2, 1, 3, 0], [2, 3, 0, 1], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]


/-- 依字串的字母 P、X、T 從右邊依序乘上生成元 -/
def evalWord (w : String) : List (Fin 8) :=
  w.toList.foldl (fun g c => comp g (if c = 'P' then P else if c = 'X' then X else T)) idG

/-- 表裡每個元素都是生成元的乘積（所以表 ⊆ 生成的子群） -/
theorem GA_words : (GA.zip wordsA).all (fun p => evalWord p.2 == p.1) = true ∧
    wordsA.all (fun w => w.toList.all (fun c => c = 'P' || c = 'X')) = true ∧
    wordsA.length = 12 := by decide
theorem G24_words : (G24.zip words24).all (fun p => evalWord p.2 == p.1) = true ∧
    words24.length = 24 := by decide

/-- 表含單位元，而且右乘生成元後仍在表裡（所以生成的子群 ⊆ 表）；元素兩兩不同 -/
theorem GA_closed : idG ∈ GA ∧ GA.all (fun g => (comp g P ∈ GA) && (comp g X ∈ GA)) = true ∧
    GA.length = 12 ∧ GA.Nodup := by decide
theorem G24_closed : idG ∈ G24 ∧
    G24.all (fun g => (comp g P ∈ G24) && (comp g X ∈ G24) && (comp g T ∈ G24)) = true ∧
    G24.length = 24 ∧ G24.Nodup := by decide

/-- ⟨P, X⟩ 是 ⟨P, X, T⟩ 的子群；T 不在 ⟨P, X⟩ 裡；−I 不在 ⟨P, X, T⟩ 裡 -/
theorem GA_sub : GA.all (fun g => g ∈ G24) = true ∧ T ∉ GA ∧ negI ∉ G24 := by decide

/-! ## 2. 元素的階 -/

def ord (g : List (Fin 8)) : Nat :=
  if g = idG then 1 else if comp g g = idG then 2 else
  if comp g (comp g g) = idG then 3 else
  if comp g (comp g (comp g g)) = idG then 4 else 0

def countOrd (L : List (List (Fin 8))) (k : Nat) : Nat := (L.filter (fun g => ord g == k)).length

/-- 階分布：⟨P, X⟩ 是 1 + 3 + 8；⟨P, X, T⟩ 是 1 + 9 + 8 + 6 -/
theorem order_dist :
    (countOrd GA 1, countOrd GA 2, countOrd GA 3, countOrd GA 4) = (1, 3, 8, 0) ∧
    (countOrd G24 1, countOrd G24 2, countOrd G24 3, countOrd G24 4) = (1, 9, 8, 6) := by
  decide

/-! ## 3. 作用在四條體對角線上 = 同構

體對角線 {v, v ⊕ 7}（一組錯卦）用 min(v, 7 − v) ∈ {0, 1, 2, 3} 標記：
0 = 坤乾、1 = 艮兌、2 = 坎離、3 = 巽震。 -/

def diagOf (v : Fin 8) : Fin 4 := f4 (min v.val (7 - v.val))

/-- g 在四條對角線上的置換，寫成長度 4 的表 -/
def act (g : List (Fin 8)) : List (Fin 4) := (List.range 4).map (fun i => diagOf (ap g (f8 i)))

def comp4 (p q : List (Fin 4)) : List (Fin 4) := (List.range 4).map (fun i => p.getD (q.getD i 0).val 0)

/-- 每個元素把錯卦對送到錯卦對（所以作用定義得好） -/
theorem respects_cuo : G24.all (fun g => (List.range 8).all (fun v =>
    diagOf (ap g (f8 (7 - v))) == diagOf (ap g (f8 v)))) = true := by decide

set_option maxHeartbeats 0 in
/-- 同態：act (g ∘ h) = act g ∘ act h -/
theorem act_hom : G24.all (fun g => G24.all (fun h => act (comp g h) == comp4 (act g) (act h))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- 單射：不同的元素給出不同的置換 -/
theorem act_injective : G24.all (fun g => G24.all (fun h => act g == act h → g == h)) = true := by
  decide +kernel

/-- 滿射：⟨P, X, T⟩ 打到 S₄ 的全部 24 個置換；⟨P, X⟩ 恰好打到 12 個偶置換 -/
theorem act_onto_S4 : allPerm4.length = 24 ∧ allPerm4.Nodup ∧
    allPerm4.all (fun p => G24.any (fun g => act g == p)) = true := by decide

/-- 偶置換：逆序數為偶 -/
def inv4 (p : List (Fin 4)) : Nat :=
  ((List.range 4).foldl (fun s i => (List.range 4).foldl (fun s j =>
    if i < j && (p.getD j 0).val < (p.getD i 0).val then s + 1 else s) s) 0)

theorem act_onto_A4 : evenPerm4.length = 12 ∧ evenPerm4.Nodup ∧
    evenPerm4.all (fun p => inv4 p % 2 == 0) = true ∧
    allPerm4.all (fun p => (inv4 p % 2 == 0) == (p ∈ evenPerm4)) = true ∧
    evenPerm4.all (fun p => GA.any (fun g => act g == p)) = true ∧
    GA.all (fun g => act g ∈ evenPerm4) = true := by decide

/-- 總結：⟨P, X⟩ ≅ A₄（作用是 12 個元素到 12 個偶置換的一一對應同態），
    ⟨P, X, T⟩ ≅ S₄（24 對 24）。群的分類定理不需要用到。 -/
theorem iso_summary :
    GA.length = 12 ∧ G24.length = 24 ∧
    G24.all (fun g => G24.all (fun h => act (comp g h) == comp4 (act g) (act h))) = true ∧
    G24.all (fun g => G24.all (fun h => act g == act h → g == h)) = true ∧
    allPerm4.all (fun p => G24.any (fun g => act g == p)) = true ∧
    evenPerm4.all (fun p => GA.any (fun g => act g == p)) = true ∧
    GA.all (fun g => act g ∈ evenPerm4) = true :=
  ⟨GA_closed.2.2.1, G24_closed.2.2.1, act_hom, act_injective, act_onto_S4.2.2,
    act_onto_A4.2.2.2.2.1, act_onto_A4.2.2.2.2.2⟩

end CubeToSU3.CubeS4

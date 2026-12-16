# ⟨P, X⟩ ≅ A₄、⟨P, X, T⟩ ≅ S₄：具體同構的 Lean 證明（2026-12-17）

檔案：`CubeS4.lean`（只用 Lean 核心，約 10 秒，Lean 4.16.0 編譯通過，只依賴 `propext`，沒有 `sorry`、`native_decide`）。元素表由 `cube_s4_gen.py` 產生，Lean 裡逐條驗證，不靠腳本。

## 補的是什麼

- PREREGISTRATION_TM1.md §6 第 4 點：「階分布 1 + 3 + 8 的 12 階群是 A₄」屬於群的分類，**尚未形式化**。
- S4_CHECK.md：⟨P, X, T⟩ ≅ S₄ 原本只用 Python 驗。

這次不走分類定理，直接給同構：群作用在四條體對角線（四組錯卦：坤乾、艮兌、坎離、巽震）上。

| 定理 | 內容 |
|---|---|
| `P_def`、`X_def`、`T_def` | 三個生成元的定義：P 循環座標、X 翻二三爻、T 對換二三爻 |
| `GA_words`、`G24_words` | 表裡每個元素都是生成元的乘積 |
| `GA_closed`、`G24_closed` | 表含單位元、右乘生成元仍在表內、元素兩兩不同，長度 12 與 24 |
| `GA_sub` | ⟨P, X⟩ ⊂ ⟨P, X, T⟩；T ∉ ⟨P, X⟩；−I ∉ ⟨P, X, T⟩ |
| `order_dist` | 階分布 1 + 3 + 8 與 1 + 9 + 8 + 6（和 S4_CHECK.md 相同） |
| `respects_cuo` | 每個元素把錯卦對送到錯卦對 |
| `act_hom`、`act_injective` | 作用是同態、一對一 |
| `act_onto_S4`、`act_onto_A4` | ⟨P, X, T⟩ 打到全部 24 個置換；⟨P, X⟩ 恰好打到 12 個偶置換 |
| `iso_summary` | 以上合起來 |

## 對照 Lean 檔的結果（各筆記「P、X、T 待對照 Lean 檔」那一條）

- 本 repo 裡**沒有** `Flavor.lean`、`Generations.lean`，也沒有 `T_not_mem`。PREREGISTRATION_TM1.md 引用的這幾個名字目前找不到原檔。
- `Cube.lean` 的 P 是矩陣 [[0,1,0],[0,0,1],[1,0,0]]，作用在座標上是 (x, y, z) ↦ (y, z, x)。S4_CHECK.md 依文字重建的是 (x, y, z) ↦ (z, x, y)，也就是 P⁻¹。兩者生成同一個子群，所以 S4_CHECK、UNIFY_DESIGN、MODULAR_MASS_CHECK、RULES_V2 裡所有關於群的結論不受影響；只有「P 往哪個方向轉」這種帶方向的說法要換成 P⁻¹ 來讀。
- X、T 在 repo 裡沒有定義。`CubeS4.lean` 現在把它們寫定了。
- TD_METHANE.md 的「座標乘積 +1 = 乾震坎艮」和 DaguaCube.lean 沿用的編號（坤0 艮1 坎2 巽3 震4 離5 兌6 乾7，陽 = +1）一致。

## 界線

- 這是有限群的計算，沒有新的物理。
- S、ST 不是帶號置換矩陣（S = (2/3)J − I），本來就不在立方體群裡；這一條 S4_CHECK.md 已說明，這裡沒有另外形式化。

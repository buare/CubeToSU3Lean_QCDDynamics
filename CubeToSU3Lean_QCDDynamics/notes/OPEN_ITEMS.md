# 白話群論舊專案：沒做完的項目清單（2026-12-17）

來源：舊專案的筆記。每項一行：是什麼、出處、現況。

## 這次做完的

| 項目 | 出處 | 結果 |
|---|---|---|
| 互補子空間「恰好」512 個的上界 | LUOPAN_DAGUA.md §1、§8 | `DaguaCube.lean` 新增 `compl_exactly_512`：φ ↦ K_φ 是 512 個矩陣和互補子空間的一一對應。64 條定理，只依賴 `propext` |
| 「階分布 1 + 3 + 8 的 12 階群是 A₄」沒形式化 | PREREGISTRATION_TM1.md §6.4、S4_CHECK.md | `CubeS4.lean`：直接給出 ⟨P, X⟩ ≅ A₄、⟨P, X, T⟩ ≅ S₄ 的同構（作用在四組錯卦上），不需要分類定理 |
| P、X、T 的定義「待對照 Lean 檔」 | S4_CHECK、UNIFY_DESIGN、MODULAR_MASS_CHECK、RULES_V2 §10、TD_METHANE | repo 裡沒有 Flavor.lean、Generations.lean。Cube.lean 的 P 是重建版的反方向（P⁻¹），子群相同，群的結論不變。X、T 現在寫定在 CubeS4.lean。見 CUBE_S4.md |
| 兩圈跑動「0.21 出頭（憑記憶）」 | RUNNING_38.md §2 | 算出 0.2106（一圈 0.2076，量到 0.2313）。交點降到 10^14.6 GeV，質子壽命更短。見 RUNNING_2LOOP.md |

## 能在專案內做、這次還沒做的

| 項目 | 出處 | 要做什麼 |
|---|---|---|
| 膠子方程右邊夸克色流的正負號、度規正負號、θ̄ 項、勞侖茲那一半 | QCD_GAP.md §4.5 | 符號約定的驗算，可以寫腳本 |
| Pati–Salam 中間尺度的兩圈與門檻 | RUNNING_38.md §4、§7 | 需要該群的兩圈係數；Bertolini 等人的表上次沒核對成功 |
| 模形式權 6 是否「不再有質量預測」 | MODULAR_MASS_CHECK.md §6 | 數參數、做數值檢查 |
| 模形式的帶電輕子質量層會不會自動給出小出關係 | KOIDE_ENTROPY.md §15 | 數值測試 |
| 小出關係改用跑動質量 | KOIDE_ENTROPY.md §15 | 換到同一能量尺度重算 |

## 等數據

| 項目 | 出處 | 等什麼 |
|---|---|---|
| P3：sin²θ₂₃ = 1/2、δ = 90° 或 270° | PREREGISTRATION_TM1_v2.md | DUNE、Hyper-K 定下 θ₂₃ 的八分區 |
| P1：sin²θ₁₂ = 0.3184 | PREREGISTRATION_TM1.md §5 | JUNO 把誤差縮到約 ±0.0016，最早可能判決 |
| 質子壽命 | RUNNING_38.md §4 | Hyper-K；但選標量之前還不能登記 |

## 開放問題（要新的假設，不是補算）

| 項目 | 出處 |
|---|---|
| 五行或大卦接到可觀測結果：五行只定一個不可觀測的位元，大卦在字典裡只剩六爻奇偶（弱1）；目前沒有具體可算的方向 | WUXING_CP.md §4、LUOPAN_DAGUA.md §6 |
| 為什麼是 45°、為什麼微中子保留 XT、兩個相位、夸克質量與混合、為什麼只能翻弱模式 | RULES_V2.md §8、KOIDE_ENTROPY.md §14 |
| 為什麼保留「權那一行」（ST 不在立方體群裡） | PREREGISTRATION_TM1.md §6.3、S4_CHECK.md |
| 是什麼把「輕子是第四色」打破的 | RUNNING_38.md §0 第 5 點 |
| 內卦用佔據、外卦用方向；格點把外卦當空間 | RULES_V2.md §8、LATTICE_STEPS.md §5 |
| 鏡像費米子能否不破壞對稱而變重（文獻上也是猜想） | STAGGERED_CHECK.md |

## 這個容器做不到的

| 項目 | 出處 | 原因 |
|---|---|---|
| 加夸克的格點計算、連續極限、大體積 | LATTICE_STEPS.md §5 | 計算量大幾個數量級 |

## 其他

- PREREGISTRATION_TM1.md 提到的 `Flavor.lean`、`Generations.lean`、`T_not_mem` 在 repo 裡找不到原檔。
- 兩份預先登記檔（PREREGISTRATION_TM1.md、_v2.md）和 wuxing_cp_sign.py 於 2026-12-17 原樣放進 `notes/preregistration/`，這次 commit 就是它們的公開時間戳記。v1 提到的 `tm1_curve.py`、`tm1_curve.csv`、`tm1_curve.png`、`MANIFEST.sha256` 沒有找到，沒有一起放上來。

# P1 的跑動修正：湯川矩陣與 κ 的一圈 RG（2026-12-23）

腳本：`rg_p1_running.py`（numpy、scipy，約 2 分鐘）與 `rg_p1_degenerate.py`（準簡併段的補算，約 13 分鐘）；完整輸出在 `rg_p1_running_output.txt`、`rg_p1_degenerate_output.txt`。本文的數字都從那兩份輸出抄來。這是講義（repo 的 `docs/PHYSICS_ALIGNMENT`）§4C 與 §5.4 第 3 項、以及作者筆記 DYNAMICS_STEP2（不在本 repo）§4.6 要的「正式算」。準簡併的結果在第 7 節；英文摘要在文末。

標記：**【輸入】** 代入的實驗值或文獻值；**【假設】** 這裡加的條件；**【結果】** 腳本算出來的。

## 0. 結論先講

問題：如果 TM1（因而 P1：sin²θ₁₂ = 1 − 2/(3cos²θ₁₃) = 0.3184）是在高能尺度 Λ 成立，跑到低能 M_Z 之後 sin²θ₁₂ 偏多少？和 JUNO 目標誤差 ±0.0016 比。

定義：Δ = sin²θ₁₂(M_Z) − 0.3184，其中低能的 sin²θ₁₃ 固定在 0.02191（P1 中心用的值），Δm² 也擬合到實驗值。所以 Δ 就是「拿低能資料檢驗 P1 時，跑動造成的偏差」。

最壞情形（Majorana 相位 α₂₁ = 0）下，|Δ| 是 JUNO 誤差的幾倍 **【結果】**：

| 情形 | 層級（最輕 0） | m₁ = 20 meV | m₁ = 50 meV | 準簡併 m₁ = 100 meV |
|---|---|---|---|---|
| 標準模型，Λ = 2×10¹⁶ GeV，正常排序 | 0.005 | 0.10 | 0.59 | 2.3 |
| 標準模型，Λ = 2×10¹⁶ GeV，反排序 | 0.57 | 0.67 | 1.16 | 2.9 |
| MSSM tanβ = 5，正常排序 | 0.05 | 1.2 | 6.9 | 27 |
| MSSM tanβ = 10，正常排序 | 0.21 | 4.6 | 27 | 113 |
| MSSM tanβ = 30，正常排序 | 2.1 | 47 | 323 | 擬合不到 |

一句話：

- **標準模型、正常排序、質量不簡併**：跑動可以忽略。最輕質量 0 時 Δ = −7.5×10⁻⁶；宇宙學 Σm < 0.12 eV 允許的上端（m₁ ≈ 30 meV）也只有誤差的 0.22 倍。DYNAMICS_STEP2 那個最小 TM1 質量項的下限 m₁ ≈ 13 meV，對應約 0.05 倍。
- **標準模型、準簡併**：m₁ 超過約 65 meV（Σm 約 213 meV）時，修正大於 JUNO 誤差。這個質量範圍已經和宇宙學上限衝突。
- **標準模型、反排序**：即使最輕質量是 0，ν₁、ν₂ 本身就近簡併（都約 50 meV），修正是誤差的 0.57 倍（Λ = 2×10¹⁶）或 0.41 倍（Λ = 10¹² GeV），不能忽略但還在誤差內。
- **MSSM**：tanβ ≥ 5 的反排序、tanβ ≥ 30 的任何情形，都已經大於誤差；很多點的修正大到 0.05 到 0.5，等於說「在 Λ 處成立的 TM1」和目前量到的 sin²θ₁₂ ≈ 0.31 直接矛盾，不只是修正。
- 方向：主導項讓標準模型的 sin²θ₁₂ 往下跑（Δ < 0），讓 MSSM 的往上跑（Δ > 0）。主導項接近抵消時（α₂₁ 接近 180°），次要項可使總修正小幅反向：相位掃描裡標準模型最多到 +1.1×10⁻⁴（最輕質量 0.1 eV）和 +9.7×10⁻⁴（0.3 eV，誤差的 0.6 倍），MSSM 最多到 −1.6×10⁻⁵（tanβ = 5，反排序）。
- 相位很重要：α₂₁ 接近 180° 時 m₁ 和 m₂ 的貢獻互相抵消，修正幾乎是 0（掃描範圍的下端，例如 MSSM tanβ = 10、m₁ = 50 meV 時只剩 1×10⁻⁴）。所以上表是上限，不是單一值。

**準簡併（第 7 節）**：標準模型裡用一圈精確解算到最輕質量 0.3 eV，修正嚴格照 |m₁ + m₂e^{iα₂₁}|²/Δm²₂₁ 放大，比例係數從 20 meV 到 0.3 eV 只變 1.4%，所以準簡併不需要超出領頭對數的處理，只是放大倍數大。最壞相位下 m₁ = 0.1、0.2、0.3 eV 時，修正是 JUNO 誤差的 2.3、9.3、21 倍；要讓修正小於誤差，α₂₁ 必須靠近 180°（0.2 eV 時要在 160° 到 235° 之間）。repo 自己的質量模型 H-TM1min 會自己定下相位：在它的質量下限 m₁ ≈ 13 meV 時 α₂₁ ≈ 180°，修正幾乎是 0；m₁ = 50 meV 時已接近最壞情形（誤差的 0.5 到 0.6 倍）。

這不改變登記的 P1 本身（登記的數字沒有說是哪個尺度）；它說的是：**只要在標準模型、正常排序、Σm 低於宇宙學上限，JUNO 量到的就可以直接和 0.3184 比，跑動修正小於誤差的四分之一。** 如果把 TM1 放在 MSSM 的高能尺度，或排序是反的，就必須帶著跑動一起比。

## 1. 方程與來源

一圈，t = ln μ，16π² d/dt **【輸入：標準文獻】**：

    16π² dκ/dt = C[(Y_e†Y_e)ᵀ κ + κ (Y_e†Y_e)] + α_κ κ
    標準模型：C = −3/2，α_κ = −3g₂² + 2T + λ，T = Tr(3Y_u†Y_u + 3Y_d†Y_d + Y_e†Y_e)
    MSSM：   C = 1，   α_κ = −(6/5)g₁² − 6g₂² + 6Tr(Y_u†Y_u)

湯川矩陣、規範耦合、λ 的一圈方程是標準形式（腳本 `beta()` 裡逐項寫出，g₁ 用 GUT 規範化，λ 用 V = (λ/4)(H†H)²）。

- Antusch, Drees, Kersten, Lindner, Ratz, PLB 519 (2001) 238，hep-ph/0108005：κ 的方程，標準模型 C = −3/2。
- Chankowski, Pluciennik, PLB 316 (1993) 312；Babu, Leung, Pantaleone, PLB 319 (1993) 191：早期的 κ 方程與 MSSM。
- Antusch, Kersten, Lindner, Ratz, NPB 674 (2003) 401，hep-ph/0305273：混合角的解析一圈式，第 3 節用來核對。
- Antusch, Kersten, Lindner, Ratz, Schmidt, JHEP 0503 (2005) 024，hep-ph/0501272（REAP）：同一套方程的整理與規範化。REAP 是 Mathematica 套件，這個容器沒有 Mathematica，所以這裡用 Python 自己寫。

m_ν 正比於 κ；整體比例 r 不影響角度。α_κ 只改整體大小，角度的跑動完全來自 C·y_τ² 那一項。

## 2. 做法

1. 從 M_Z 往上跑規範耦合、湯川、λ 到 Λ **【輸入】**：1/α = 127.93、sin²θ_W = 0.23129、α_s = 0.1180、m_h = 125.25 GeV；費米子在 M_Z 的跑動質量取 Xing、Zhang、Zhou（PRD 86, 013013, 2012）的典型值（m_t = 172.1、m_b = 2.86、m_τ = 1.7462 GeV 等）。MSSM：M_Z 到 M_S = 1 TeV 用標準模型，M_S 處 y_t → y_t/sinβ、y_b, y_τ → /cosβ，再用 MSSM 跑到 Λ。
2. 在 Λ 放一個**嚴格 TM1** 的 κ **【假設】**：U = U_TB · R₂₃(θ, φ) · diag(1, e^{iα₂₁/2}, e^{iα₃₁/2})，第一直行 |U_i1|² = (2/3, 1/6, 1/6)。α₂₁、α₃₁ 是自由輸入（在 Λ 處給定）。
3. 整個系統（含 3×3 複對稱 κ）往下跑回 M_Z。
4. 調 Λ 處的三個質量和 (θ, φ)，使 M_Z 處 Δm²₂₁ = 7.49×10⁻⁵ eV²、Δm²₃₁ = 2.513×10⁻³ eV²（反排序用 Δm²₃₂ = −2.484×10⁻³ eV²）、sin²θ₁₃ = 0.02191、sin²θ₂₃ = 0.50、最輕質量 = 指定值 **【輸入】**。
5. 讀 sin²θ₁₂(M_Z)，算 Δ。

掃描的自由輸入：最輕質量 0 到 100 meV、α₂₁（8 個值）、α₃₁（0、π）、正常與反排序、tanβ = 5、10、30、50、Λ = 10¹² 與 2×10¹⁶ GeV、δ 的兩支、sin²θ₂₃ = 0.45 到 0.55。

## 3. 核對

- **κ 矩陣 ODE 對精確解** **【結果】**：Y_e 對角時，一圈方程逐元素可解，κ_fg(M_Z) = r·J_f·J_g·κ_fg(Λ)。腳本用全 1 的 κ 和一個隨機複對稱 κ 分別核對，完整 ODE 和這個式子差 4×10⁻¹⁵。角度只由 J_τ/J_e 決定：標準模型（Λ = 2×10¹⁶）是 1 + 3.3×10⁻⁵；MSSM tanβ = 10、30、50 是 1 − 1.5×10⁻³、1 − 1.5×10⁻²、1 − 5.3×10⁻²。
- **領頭對數式**（Antusch 等 2003）：Δθ₁₂ ≈ (C/32π²) sin2θ₁₂ s₂₃² |m₁ + m₂e^{iα₂₁}|²/Δm²₂₁ ∫y_τ² dt。修正小於約 0.02 時，它和完整解差 2% 到 5%（例如標準模型 m₁ = 50 meV：完整解 −9.50×10⁻⁴，近似式 −9.67×10⁻⁴）。修正大的時候近似式失效，這是預期的。
- **θ₁₃ 幾乎不跑**：標準模型 m₁ = 50 meV 時 Δsin²θ₁₃ = −1.2×10⁻⁷。所以「低能 θ₁₃ 代進 TM1 式」和「高能 θ₁₃ 代進去」都給 0.3184；偏差全在 θ₁₂。低能的 |U_e1|² 從 2/3 變成 0.66760。
- **θ₂₃ 與 δ 支**：δ ≈ 90° 和 270° 兩支給的 Δ 一樣到四位；sin²θ₂₃ 從 0.45 到 0.55 時 Δ 變約 ±7%（因為式子裡有 s₂₃²）。

## 4. 修正剛好等於 JUNO 誤差的質量（α₂₁ = 0）

| 情形 | 正常排序 | 反排序 |
|---|---|---|
| 標準模型 Λ = 2×10¹⁶ | m₁ = 65.1 meV（Σm = 213 meV） | m₃ = 42.7 meV（Σm = 173 meV） |
| 標準模型 Λ = 10¹² | m₁ = 77.2 meV（Σm = 247 meV） | m₃ = 59.6 meV（Σm = 215 meV） |
| MSSM tanβ = 5，Λ = 2×10¹⁶ | m₁ = 18.3 meV（Σm = 92 meV） | 最輕質量 0 時已超過 |
| MSSM tanβ = 10，Λ = 2×10¹⁶ | m₁ = 7.7 meV（Σm = 70 meV） | 最輕質量 0 時已超過 |
| MSSM tanβ = 10，Λ = 10¹² | m₁ = 9.5 meV（Σm = 73 meV） | 最輕質量 0 時已超過 |
| MSSM tanβ = 30 或 50 | 最輕質量 0 時已超過 | 最輕質量 0 時已超過 |

和 P1 帶寬（0.3171 到 0.3196，半寬約 0.0013，來自 θ₁₃ 的誤差）比，結論一樣。

## 5. 「擬合失敗」是什麼意思

MSSM tanβ = 30、50 的較重質量和反排序，腳本找不到一組在 Λ 處嚴格 TM1、跑下來又符合低能資料的參數（或數值沒收斂）。在那之前的一列，Δ 已經是 0.3 到 0.5，sin²θ₁₂ 跑到 0.6 以上，遠離量到的約 0.31。所以那些角落的意思是「Λ 處的 TM1 和現有資料不相容」，不是「修正比較大」。腳本遇到第一個失敗就跳過更重的質量。

## 6. 界線

- 一圈。κ 的兩圈方程裡和味有關的項，是 (Y_e†Y_e)κ 再乘 g²、λ、y_t² 等除以 16π²，量級估計是一圈的幾個百分比；這裡沒有實作，所以數字要當成一圈的結果，誤差預算見 §7.4。
- **沒有重的右手微中子**：假設 Λ 以下就只有 Weinberg 算符。如果 TM1 來自 Λ 以上的翹翹板，而右手微中子質量在 Λ 和 M_Z 之間，Y_ν 會另外貢獻，而且可能比 y_τ 大很多；那要另外寫翹翹板的 RG，這次沒有做。
- MSSM：M_S = 1 TeV，只做樹圖匹配，沒有 tanβ 增強的閾修正；M_S 改變只動對數，影響小。規範耦合在 M_S 連續。
- 從 M_Z 起就是六味夸克、沒有頂夸克門檻（同 RUNNING_2LOOP.md）。Y_u、Y_d 取對角：一圈時它們只以跡出現在 κ 和 Y_e 的方程，CKM 不影響結果。
- 相位掃描是格點（α₂₁ 每 45°），範圍的下端應該在 α₂₁ = 180° 附近那一格；完全抵消的確切位置沒有細掃。
- Δm²、θ₂₃ 用的是 NuFIT 5.2 附近的值，不是最新全域擬合；換成新值只會小幅移動數字。
- 沒有新的物理主張：這裡只把標準的跑動方程套到 P1 上，回答「P1 能不能直接拿低能資料比」。

## 7. 準簡併段補算（`rg_p1_degenerate.py`，2026-12-23）

同一套方程和輸入（直接 import `rg_p1_running.py`）。因為 Y_e 在帶電輕子質量基底是對角的，一圈方程對 κ 逐元素精確可解，κ(M_Z) = r·J·κ(Λ)·J（第 3 節已核對完整矩陣 ODE 和這個式子差 4×10⁻¹⁵）。所以下面每個數都是**一圈精確**的：準簡併時 m²/Δm² 的大放大完整算進去，沒有用小量展開。

### 7.1 標準模型，延伸到 0.3 eV（α₂₁ = α₃₁ = 0，最壞情形）**【結果】**

Δ = sin²θ₁₂(M_Z) − 0.3184。F = |m₁ + m₂e^{iα₂₁}|²/Δm²₂₁（低能值）是領頭對數式裡的放大因子。「倍數」是 |Δ|/0.0016。

| 最輕質量 | Σm（正常排序） | Δ，正常排序，Λ = 2×10¹⁶ | 倍數 | Δ，反排序，Λ = 2×10¹⁶ | 倍數 | Δ，正常排序，Λ = 10¹² |
|---|---|---|---|---|---|---|
| 0 | 59 meV | −7.5×10⁻⁶ | 0.005 | −9.2×10⁻⁴ | 0.57 | −5.3×10⁻⁶ |
| 50 meV | 172 meV | −9.5×10⁻⁴ | 0.59 | −1.85×10⁻³ | 1.16 | −6.8×10⁻⁴ |
| 80 meV | 255 meV | −2.41×10⁻³ | 1.51 | −3.31×10⁻³ | 2.07 | −1.72×10⁻³ |
| 100 meV | 312 meV | −3.76×10⁻³ | 2.35 | −4.65×10⁻³ | 2.91 | −2.68×10⁻³ |
| 150 meV | 458 meV | −8.42×10⁻³ | 5.26 | −9.31×10⁻³ | 5.82 | −6.00×10⁻³ |
| 200 meV | 606 meV | −1.49×10⁻² | 9.32 | −1.58×10⁻² | 9.87 | −1.06×10⁻² |
| 300 meV | 904 meV | −3.33×10⁻² | 20.8 | −3.41×10⁻² | 21.3 | −2.38×10⁻² |

- **放大律**：Λ = 2×10¹⁶ 時 Δ/F 從 −7.03×10⁻⁶（20 meV）到 −6.93×10⁻⁶（300 meV），只變 1.4%；Λ = 10¹² 時約 −5.0×10⁻⁶。也就是說在標準模型裡，準簡併的修正就是領頭對數式乘上 m²/Δm²₂₁，沒有非線性的意外。要到 F 接近 1/|J_τ/J_e − 1| ≈ 3×10⁴（質量約 0.75 eV，已超出 KATRIN 上限）才會明顯偏離。
- **解析核對**：領頭對數式 Δ ≈ −(ε/2) sin²2θ₁₂ s₂₃² F，ε = J_τ/J_e − 1 = 3.29×10⁻⁵，給 −7.1×10⁻⁶·F；精確解小約 2%，差在 θ₁₃ 的 cos 因子這類高階項。
- 反排序在準簡併時和正常排序幾乎一樣，因為三個質量都差不多。

### 7.2 相位細掃 **【結果】**

α₂₁ 每 5°、α₃₁ 每 60°（相位在 Λ 處給定，對 α₃₁ 取最壞）。標準模型，Λ = 2×10¹⁶：

| 最輕質量 | 正常排序：Δ 範圍 | 正常排序：修正在誤差內需要的 α₂₁ | 反排序：需要的 α₂₁ |
|---|---|---|---|
| 0 | −7.5×10⁻⁶ | 任何 | 任何 |
| 50 meV | −9.8×10⁻⁴ 到 +2.9×10⁻⁵ | 任何 | 65° 到 330° |
| 100 meV | −3.9×10⁻³ 到 +1.1×10⁻⁴ | 120° 到 275° | 130° 到 270° |
| 200 meV | −1.5×10⁻² 到 +4.3×10⁻⁴ | 160° 到 235° | 160° 到 235° |
| 300 meV | −3.4×10⁻² 到 +9.7×10⁻⁴ | 170° 到 225° | 170° 到 225° |

Λ = 10¹² 的窗口稍寬（例如 200 meV 時 155° 到 245°），見輸出 B 節。

- 主導項讓修正往下。只有主導項接近抵消（α₂₁ 接近 180°）時，次要項才會讓總修正小幅往上：掃描格點上最多 +1.1×10⁻⁴（0.1 eV）和 +9.7×10⁻⁴（0.3 eV）。這些次要項在 α₂₁ = 180° 兩側不對稱，也隨 α₃₁ 變（例如 0.3 eV、α₂₁ = 190° 時，α₃₁ 從 0 到 300° 給 +5.3×10⁻⁴ 到 +8.4×10⁻⁴）。
- 窗口不完全對稱於 180°，是因為對 α₃₁ 取了最壞值，加上 5° 的格點。

### 7.3 repo 的質量模型 H-TM1min **【結果，在 H-TM1min 假設下】**

H-TM1min（講義 §4C：M_ν = a·1 + b·E₂₃ + c·N，5 個實參數）自己定下 Majorana 相位，所以跑動修正不是一個範圍，而是 m₁ 的函數。做法：把這個矩陣放在 Λ，用同一個 J 跑到 M_Z，再擬合低能的 Δm²₂₁、Δm²₃₁、sin²θ₁₃ = 0.02191、sin²θ₂₃ = 0.50 和指定的 m₁（正常排序）。R = sin²θ₁₂ − (1 − 2/(3cos²θ₁₃))，兩者都用 M_Z 的值，就是拿低能資料檢驗 P1 時的偏差。不跑動時（J = 1）R 是 7×10⁻¹⁵，核對通過。每個 m₁ 有一到兩支解，表裡列兩支的範圍（|R|/0.0016）。

| m₁ | Σm | 低能 α₂₁ | 標準模型 Λ = 2×10¹⁶ | 標準模型 Λ = 10¹² | MSSM tanβ = 5 | MSSM tanβ = 10 |
|---|---|---|---|---|---|---|
| 13.2 meV（下限） | 81 meV | 約 180° | 0.001 | 0.001 | 0.001 到 0.015 | 0.02 到 0.04 |
| 15 meV | 85 meV | 約 127° 或 233° | 0.005 到 0.020 | 0.004 到 0.014 | 0.06 到 0.23 | 0.24 到 0.90 |
| 20 meV | 96 meV | 約 88° 或 272° | 0.04 到 0.07 | 0.03 到 0.05 | 0.44 到 0.79 | 1.7 到 3.1 |
| 30 meV | 120 meV | 約 56° 或 304° | 0.14 到 0.20 | 0.10 到 0.14 | 1.7 到 2.3 | 6.5 到 9.0 |
| 50 meV | 172 meV | 約 33° 或 327° | 0.50 到 0.60 | 0.35 | 5.7 到 6.9 | 27 |
| 100 meV | 312 meV | 約 ±16° | 2.4 | 1.6 | 26 到 28 | 107 |

- 這個模型的質量越接近下限，Majorana 相位 α₂₁ 越接近 180°，正好是跑動互相抵消的情形；m₁ 一大，相位就往 0 靠，修正接近最壞值。
- 標準模型下，H-TM1min 在 Σm < 0.12 eV 的範圍內（m₁ ≲ 30 meV），修正小於 JUNO 誤差的五分之一。
- MSSM tanβ = 10 時，m₁ 在 15 到 20 meV 之間就超過誤差（15 meV 時兩支是 0.24 和 0.90 倍，20 meV 時已是 1.7 到 3.1 倍）。
- 宇宙學背景 **【輸入】**：Planck 2018 給 Σm < 0.12 eV；DESI DR2 BAO 加 CMB，在 ΛCDM 下給 Σm < 0.0642 eV（95%，arXiv:2503.14744）。後者若成立，H-TM1min（Σm ≥ 81 meV）和反排序（Σm ≥ 99 meV）都有壓力，正常排序的 m₁ 只能到約 4 meV，修正小於誤差的百分之一。實驗室的 KATRIN 只給 m_ν < 0.45 eV（90% CL，2025），仍然允許準簡併。

### 7.4 誤差預算 **【結果】**

標準模型，Λ = 2×10¹⁶，正常排序，m₁ = 0.1 eV，α₂₁ = 0，基準 Δ = −3.756×10⁻³：

| 改變 | Δ 的相對變化 |
|---|---|
| y_τ(M_Z) −2% 或 +2% | −3.9%、+4.0%（Δ 正比於 ∫y_τ²） |
| Λ = 10¹⁴ 或 10¹⁸ GeV | −15%、+11% |
| sin²θ₂₃ = 0.45 或 0.55 | −7.5%、+7.6% |
| κ 的兩圈項 | 估計幾個百分比，沒有算 |

所以標準模型裡準簡併的修正大約準到 ±10%，主要的不確定是「TM1 在哪個尺度成立」，不是計算本身。這比判斷「是不是超過 JUNO 誤差」需要的精度高很多。

### 7.5 這一節新增的結論

- 「準簡併時要正式算」這件事算完了：標準模型裡修正嚴格照 m²/Δm²₂₁ 放大，0.3 eV 時最壞是 −0.033，是 JUNO 誤差的 21 倍；要讓它在誤差內，α₂₁ 必須靠近 180°。
- 結論的方向不變：標準模型、Σm 低於宇宙學上限時，跑動可以忽略；準簡併質量在 ΛCDM 假設下已被宇宙學排除，只有實驗室上限還允許。
- H-TM1min 的修正由模型決定，在它的質量下限附近幾乎是 0。

---

## English summary

Scripts `rg_p1_running.py` and `rg_p1_degenerate.py` integrate the one-loop RGEs of the gauge couplings, λ, the Yukawa matrices Y_u, Y_d, Y_e and the Weinberg-operator coefficient κ (SM: C = −3/2; MSSM: C = 1; Antusch et al. 2001, 2003, REAP 2005). A κ that is exactly TM1 is placed at Λ and run to M_Z, and the high-scale parameters are fitted so that the low-energy Δm², sin²θ₁₃ = 0.02191, sin²θ₂₃ and the lightest mass take given values. Δ = sin²θ₁₂(M_Z) − 0.3184 is then the running shift seen when P1 is tested with low-energy data; it is compared with JUNO's target uncertainty 0.0016. With Y_e diagonal the one-loop solution is exact, κ(M_Z) = r·J·κ(Λ)·J (checked against the full matrix ODE to 4×10⁻¹⁵), so all numbers are exact at one loop, including the m²/Δm²₂₁ enhancement.

- SM, normal ordering, Λ = 2×10¹⁶ GeV, worst phase α₂₁ = 0: Δ = −7.5×10⁻⁶ (m₁ = 0), −9.5×10⁻⁴ (50 meV), −3.8×10⁻³ (100 meV), −1.5×10⁻² (200 meV), −3.3×10⁻² (300 meV), i.e. 0.005, 0.59, 2.3, 9.3 and 21 times the JUNO uncertainty. The shift equals 0.0016 at m₁ = 65 meV (Σm = 213 meV). Inverted ordering gives 0.57 times the uncertainty already at m₃ = 0.
- Quasi-degenerate scaling: Δ/F, with F = |m₁ + m₂e^{iα₂₁}|²/Δm²₂₁, is −7.0×10⁻⁶ and changes by only 1.4% between 20 meV and 0.3 eV, so in the SM the leading-log formula holds throughout; the degenerate case is a large multiplier, not a breakdown of the approximation.
- Phases: keeping |Δ| below 0.0016 at m₁ = 0.1 / 0.2 / 0.3 eV requires α₂₁ (at Λ) in 120°–275° / 160°–235° / 170°–225° (normal ordering, Λ = 2×10¹⁶).
- The repository's mass model H-TM1min fixes the Majorana phases itself. At its lower bound m₁ ≈ 13 meV, α₂₁ ≈ 180° and the shift vanishes; in the SM it stays below one fifth of the uncertainty for m₁ ≲ 30 meV and reaches 0.5–0.6 times it at 50 meV. In the MSSM with tanβ = 10 it exceeds the uncertainty somewhere between m₁ = 15 and 20 meV.
- Direction: the leading term lowers sin²θ₁₂ in the SM and raises it in the MSSM. When the leading term nearly cancels (α₂₁ near 180°), subleading terms can give a small shift of the opposite sign: in the phase scan up to +1.1×10⁻⁴ (SM, 0.1 eV) and +9.7×10⁻⁴ (SM, 0.3 eV, 0.6 times the uncertainty).
- MSSM: the shift is upward and much larger (tanβ = 10, normal ordering: above the uncertainty from m₁ ≈ 8 meV); for large tanβ, TM1 at Λ is incompatible with the measured sin²θ₁₂.
- Uncertainty of the SM degenerate numbers: about ±10%, dominated by the choice of Λ (10¹⁴ to 10¹⁸ GeV: −15% / +11%); y_τ ±2% gives ±4%, sin²θ₂₃ 0.45–0.55 gives ±7.5%; two-loop κ terms are estimated at a few percent and not computed.
- Limitations: one loop; no right-handed-neutrino thresholds between Λ and M_Z; tree-level MSSM matching at M_S = 1 TeV; no top threshold. Nothing here changes the registered P1. It says when the registered value can be compared directly with low-energy data (SM, Σm below the cosmological bounds) and when running must be included.

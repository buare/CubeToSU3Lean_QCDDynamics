# CubeToSU3Lean_QCDDynamics 證明綱領

### 立方體上點群薛丁格形式導致可以推導出 SU(3)

> 繁體中文版 · [English version](PROOF_OUTLINE.en.md)
>
> 這份綱領對照的原始碼版本是 commit e433a3c。文中每個定理名、檔名都在原始碼裡逐一找過；英文版是同一份內容的忠實翻譯，定理名、檔名與 commit 對照完全一致。
>
> 全文順著作者的動機寫：從立方體出發，想湊出薛丁格形式 Hψ = Eψ。起承轉合是這條路上的四段，每一段開頭都先說「為什麼走這一步」。

## 總覽

這份綱領說的是一條從立方體走到 SU(3) 的路。一句話說完：

> **從立方體的循環轉動造出三能階哈密頓量 H = iD，再由 H 造出 H² − 2I。用立方體的四個對稱共軛這兩個哈密頓量，換成反厄米生成元後取實李閉包，就得到整個 su(3)；取指數，打滿 SU(3)。**

| 段落 | 這一步做什麼 | 對應的 Lean 定理 |
|---|---|---|
| **動機** | 立方體沿乾坤軸投影到平面上，是正六邊形加中心兩點，樣子很像基本粒子分類裡的八正道。於是問：能不能從立方體湊出薛丁格形式 Hψ = Eψ？ | 這一步提出問題，不是定理 |
| **起** | 取立方體繞乾坤軸轉 120° 的循環 P，做出 D = P − P²。D 就是和坤頂點 (−1, −1, −1) 的外積；它把乾、坤送到零，把其餘六個頂點送到 A₂ 六個根的兩倍。 | `D_eq_P_sub_P_sq`、`CubeInD.D_eq_crossMat_kun`、`CubeInD.cube_in_D` |
| **承** | H = iD 是具體的三能階系統：乾坤軸能量為 0，另兩個能階是 −√3、+√3。把問題擴大到所有 3×3 無跡厄米矩陣（乘上 −i 就是 su(3)），su(3) 就成為要生成的目標；再建立從整個 su(3) 到 SU(3) 的指數滿射，當作工具。 | `CubeInDSpectrum.H_spectrum`、`expSU3_surjective` |
| **轉** | 證明的關鍵。由 H 造出第二個無跡厄米矩陣 H₂ = H² − 2I，它滿足 −iH₂ = B = i(D² + 2I)。用恆等與三個座標軸半轉共軛 D 和 B，這八個矩陣的實李閉包就是整個 su(3)；接上指數滿射，SU(3) 的每個元素都是這個閉包裡某個元素的指數。 | `CubeGeneratesSu3.cubeLieClosure_eq_su3`、`cube_generates_SU3` |
| **合** | 把得到的 SU(3) 當成格點的連結群：三個方向分別放 P⁻¹、S = diag(1, −1, −1)、I，得到一個怎麼換規範都去不掉、Wilson 作用可以直接算出的不平坦聯絡。這是前面群結構的一個應用。 | `cubeConn_not_flat`、`cubeConn_not_pureGauge`、`cubeConn_wilsonAction` |

H₂ 那一步是代數換寫：`D_squared` 給出 D² = −3I + J，所以 H² − 2I = −D² − 2I = I − J，而 −i(I − J) = i(J − I) = B。Lean 裡對應的是 `Bc_eq_I_smul`（B = i(D² + 2·1)），沒有另外以 H₂ 為名的定理。

「轉」在正文分成四處。轉一到轉三確認立方體本來就在 su(3) 裡：演化 e^(θD) 回到立方體的轉動 P，六個頂點是 A₂ 的根，完整點群在 su(3) 上的作用像是 S₄。轉四是主定理，從立方體出發生成整個 su(3)。生成證明只用到恆等和三個座標軸半轉這四個對稱；S₄ 刻畫的是完整點群的作用，是另一件事。

Lean 證的是這條路上每一步的數學。「立方體像八正道」「想湊出 Hψ = Eψ」是作者的動機，不是物理主張；README 自己也說貢獻是「組織方式」加上「形式化驗證」，不宣稱推出新物理。

- **對象**：本 repo 的 `main`，commit e433a3c（新增 `CubeGeneratesSu3`：立方體的對稱共軛 D 和 B = i(J − 1)，這些共軛的實李閉包就是整個 su(3)，見「轉四」；`LatticeGauge` 新增謂詞 `ReverseInv`，`WilsonAction` 補上每面算一次的歸一化。之前證明上的里程碑是 94547cf 新增的 `CubeInD`、`CubeInDSpectrum`、`CubeQubits`，以及 037cfbe 新增的 `WeylS4`）。
- **規模**：`CubeToSU3/` 底下 68 個 .lean 檔（含 `CG/` 子資料夾 11 個與稽核用的 `Check.lean`），根檔 `CubeToSU3.lean` 把 `Check` 以外的全部模組都 import 進來；根目錄的診斷檔 `ProbeExp*.lean` 不在其中。
- **工具鏈**：Lean v4.16.0、Mathlib v4.16.0。
- **稽核檔**：`CheckAll.lean` 有 488 條 `#print axioms`（037cfbe 為 `WeylS4` 新增 29 條；94547cf 為 `CubeInD` 新增 13 條、`CubeInDSpectrum` 新增 12 條、`CubeQubits` 新增 9 條；e433a3c 為 `CubeGeneratesSu3` 新增 5 條、為 `LatticeGauge` 和 `WilsonAction` 的歸一化新增 6 條；之後 `HermitianCommutant` 新增 15 條、`FlavourA4` 61 條、`FlyingStar` 94 條、`MesonNonet` 15 條、`RingNine` 28 條、`RootCycle` 30 條），`CubeToSU3/Check.lean` 另有 119 條，`CheckCG.lean` 8 條。
- **建置狀態**：專案的回報是 `lake build` 通過、稽核輸出沒有 `sorryAx`（見 [`VERIFICATION.md`](../VERIFICATION.md)）。e433a3c 推上去之前，作者在本機跑過 `lake build` 和 `CheckAll.lean`，新加的定理只依賴 `propext`、`Classical.choice`、`Quot.sound`。之後只改註解和文件的 c69b802 也在本機重跑過整包 `lake build` 和 `CheckAll.lean`，稽核輸出沒有 `sorryAx`。2026-12-25 加入 `FlyingStar`、`MesonNonet`、`RingNine`、`RootCycle` 後，作者又在本機重跑整包 `lake build` 和 `CheckAll.lean`，488 條全部列出，沒有 `sorryAx`，完整輸出在 [`checkall-2026-12-25.log`](../verification/checkall-2026-12-25.log)。這份綱領依原始碼整理，撰寫時沒有重新建置。

一個讀者最該先知道的事：**原本通往 SU(3) 的主線（從 `Core` 經 `SU3Global` 到 exp 滿射）不 import `Cube.lean`，但立方體藏在 D 的定義裡**。這條主線只用到 D 這個「三個點上的循環」，而這個 D 逐格就是和立方體頂點坤 (−1, −1, −1) 做外積的矩陣（`CubeInD.D_eq_crossMat_kun`），也就是 D v = v × (1, 1, 1)。所以立方體不是這條主線 import 進來的前提，而是寫進 D 本身；`QianKunAxis`、`RootMatch`、`CubeInD` 這幾個檔把這件事明白證出來。新的生成定理 `CubeGeneratesSu3`（「轉四」）則不同：它經 `CubeInDSpectrum` → `CubeInD` → `RootMatch` → `QianKunAxis` 間接 import `Cube.lean`（見附錄 A）。

## 動機

作者轉述陶哲軒的看法：AI 做的證明常靠暴力搜尋，最後只剩下「通」；人的證明則有動機和起點，讀的人知道每一步為什麼要走。（這是作者轉述的大意，不是直接引文。）Lean 能檢查每一步都成立，卻不會說明為什麼往這裡走。所以這一節記下作者的起點，後面起承轉合每一段的開頭，也都會說那一步在這條路上的位置。

作者的起點是這樣：立方體沿乾坤軸投影到平面上，是一個六邊形加上中心兩點，樣子很像基本粒子分類裡的八正道（eightfold way）。所以立方體的八個點是一條線索，暗示它和量子有關。講到量子，第一個想到的就是 Hψ = Eψ，於是目標是從立方體湊出這個形式，並且往外推廣。整個推導就是順著這個想望走出來的：

1. **找一個藏著立方體的算子。** D = P − Pᵀ 逐格就是和坤頂點 (−1, −1, −1) 的外積，也就是 D v = v × (1, 1, 1)（`D_eq_crossMat_kun`、`D_eq_P_sub_transpose`）。
2. **把它變成哈密頓量的形式。** D 是實的反對稱矩陣，所以 H = iD 是厄米矩陣，可以寫成 Hψ = Eψ，時間演化 e^(−iHt) = e^(Dt)（`H_isHermitian`）。
3. **解出能階。** 乾坤軸 (1, 1, 1) 是零能量態（`H_mulVec_axis`）；另外兩個態是三個座標輪換的傅立葉模 (1, ω, ω²) 和 (1, ω², ω)，ω = (−1 + i√3)/2，能量分別是 −√3 和 +√3（`H_spectrum`），√3 正好是 (1, 1, 1) 的長度。立方體其餘六個點被 D 送到垂直於軸的平面上，是 A₂ 的六個根的兩倍（`cube_in_D`），在 e^(Dt) 之下一起繞軸轉。
4. **再走到 su(3) 和 SU(3)。** D 自己只是 su(3) 的一個方向；要長出整個 su(3)，還要用立方體的對稱去共軛 D 和由它造出的 B（「轉四」）。這就是下面「起承轉合」的內容。

### 另一條路與開放的方向

上面那條路走的是體對角線（乾坤軸）的方向。立方體上還有別的薛丁格形式：

- **三位元：頂點本身當基底態**（已證）。八卦是三爻，立方體的八個點就是三個量子位元的八個基底態。「一次翻一爻」的鄰接矩陣正好是 X₁ + X₂ + X₃，能量是 3、1、−1、−3，重數 1、3、3、1，特徵向量是 Walsh 向量（`CubeQubits.cube_three_qubits`、`energy_multiplicities`）。
- **立方體上的自由粒子**（譜已證）。立方體圖的拉普拉斯本徵值是 0、2、4、6，重數 1、3、3、1（`CG/LatticeLaplacian` 的 `laplacian_eigen`、`spectrum_multiplicities`）。這些值正好是 3 減去三位元那條的能量，特徵向量也同樣按陽爻個數分層；這個對應 repo 沒有寫成一條定理。
- **三個面軸的外積**（開放）。和 (1, 0, 0)、(0, 1, 0)、(0, 0, 1) 做外積的三個矩陣生成 so(3)，就是自旋 1 的系統。repo 還沒有形式化這一條。

這也表示可能還有其他形式能在立方體上導出、產生其他的量子系統；這是開放的方向。

以上是作者的動機和數學對應：有哈密頓量的形式，不代表描述了某個真實的物理系統。

## 起：三個點上的循環

**為什麼走這一步。** 要湊出 Hψ = Eψ，先要一個算子，而且它得帶著立方體。八正道的影子是沿乾坤軸看下去的六邊形，六邊形最自然的對稱是繞軸轉 120°，也就是把座標輪換一次的 P。所以從 P 出發做算子，再證明做出來的 D 真的就是立方體頂點的外積。

要回答的問題是：只拿一個整數 3×3 矩陣當種子，能不能一步一步把它搬進 su(3)、SU(3) 和格點規範場，而且每一步都讓 Lean 檢查過。這個種子是 D = P − P²。

P 是把座標 (x, y, z) 轉成 (y, z, x) 的置換矩陣，也就是三個點上的循環，轉三次回到原處（`P_cubed`：P³ = I）。D 是「往前轉一次」減「往前轉兩次」（`D_eq_P_sub_P_sq`）。這個差有兩個好性質，都在 `Core` 裡用整數算完：

- **D 是繞 (1, 1, 1) 軸的外積**：`D_is_cross`（在 `CrossProduct`）證 D 作用在向量 v 上就是 v × (1, 1, 1)，順序反過來會差一個負號。這條軸就是立方體的乾坤對角線；`CubeInD.D_eq_crossMat_kun` 更直接證出 D 這個矩陣就是坤頂點 (−1, −1, −1) 的外積矩陣，`D_eq_P_sub_transpose` 則證 D = P − Pᵀ。
- **D 的平方很乾淨**：`D_squared` 證 D² = −3I + J（J 是全 1 矩陣），所以 D 在垂直於軸的平面上像一個放大了 √3 倍的 90° 旋轉。

同一層還有根鏈 [E₀₁, E₁₂] = E₀₂ 這類整數交換子（`E01_E12` 等三條）。`Core` 只用 Lean 核心、全部用 `decide` 跑完，整個證明就從這幾行整數等式開始。立方體本身（八個頂點 {0, 1}³，也就是八卦）在 `Cube` 裡，原本通往 SU(3) 的 exp 滿射那條鏈不 import 它（新的 `CubeGeneratesSu3` 會間接 import），但如上所說，D 本身就是和立方體頂點的外積。

## 承：把 D 放進 su(3)，建立 su(3) 到 SU(3) 的指數滿射

**為什麼走這一步。** 有了 H = iD，下一個問題是：這種哈密頓量住在什麼空間裡，它產生的時間演化 e^(Dt) 又住在哪裡。3×3 無跡的反厄米矩陣（乘上 i 就是無跡的厄米哈密頓量）構成 su(3)，時間演化構成 SU(3)。所以這一段把 D 放進 su(3)，把目標擴大成整個 su(3)，再證明從 su(3) 取指數打得到 SU(3) 的每一個元素；「轉四」用的就是這個指數滿射。

承接的工作是把同一個整數 D 原封不動地往上搬，每換一層數系都證明「搬過來的還是原來那個」。這一段沒有新想法，只有一層一層的地基。

1. **整數到高斯整數**（`CompactSU3`）。`Dg_eq_image_of_core_D` 證高斯整數格點裡的 D 正是 `Core` 那個 D 的像。
2. **到實數，得到 su(3)**（`CompactSU3Real`）。`coeffLinearMap_injective` 和 `coeffLinearMap_surjective` 合起來說：八個實數座標和「3×3 反厄米、無跡的複矩陣」一一對應。`bracketR_mem` 證交換子留在裡面，所以這是一個李代數。`integer_adD_scalar_extension` 保證整數層的 ad D 和實數層的是同一個運算。
3. **取指數，得到 SU(3)**（`SU3Group` → `SU3Global`）。`exp_mem_SU3` 證 su(3) 的元素取指數會落在 SU(3)。
4. **反過來每個 SU(3) 元素都打得到**（`SU3Surjectivity` → `SU3SpectralStage1`…`5`）。`SU3Surjectivity` 先在「么正矩陣可以對角化」的假設下證 exp 滿射；五個 Stage 檔用 Cayley 變換把這個三維么正譜定理自己證出來（`unitarySpectralTheorem3`），於是 `expSU3_surjective` 成為無條件的定理。
5. **把立方體的對稱搬上 su(3)**（`Weyl` → `WeylReal`）。立方體的 48 個帶號置換以共軛作用在 su(3) 的高斯整數格點上，`cubeActR_bracket` 證它保持括號，`cube_48_kernel_2_image_24` 證核恰好是 ±I、像恰好 24 個元素。這 24 個是什麼群，留到「轉」回答。

到這裡為止，su(3) 和 SU(3) 是照教科書的定義建出來的，立方體只是一組作用在上面的對稱。

## 轉：從立方體長出整個 su(3)

**為什麼走這一步。** 「承」搭好的 su(3) 和 SU(3) 是照教科書的定義建的，立方體還只是外面的一組對稱。動機說八個點是線索，那就要回頭驗證線索真的在裡面：薛丁格演化走一段時間，會不會回到立方體的轉動？八正道影子上的六個點，是不是真的就是根？立方體的點群作用在 su(3) 上，是什麼群？前三個轉折分別回答這三個問題；第四個是整份證明的關鍵：立方體的對稱作用在 D 和由它造出的 B 上，能不能長出整個 su(3)。

轉的地方有四處，每一處都在「立方體」和「su(3)」這兩個原本分開的東西之間搭一座橋：前三處分別建立旋轉、根系與群作用的對應，第四處證明立方體構造出的生成元，其實李閉包就是整個 su(3)。

### 轉一：D 取指數，回到立方體的旋轉 P

e^(θD) 就是哈密頓量 H = iD 走了時間 θ 的演化 e^(−iHθ)。D 是從 P 做出來的，而 `LinkFromD` → `ExpStage1` → `ExpStage2` 證明它還會回到 P：`exp_theta_DmatM` 證 exp(θ·DmatM) = PmatM，θ = 2π/(3√3)。符號在這裡寫清楚：令 P(x, y, z) = (y, z, x)（就是 `Cube.P` 的矩陣），則 D = P − P²；`LinkFromD` 的 `DmatM` 是 −D（`Dc_eq_neg_DmatM`），`LatticeNonFlat` 的 `PmatM` 是 P⁻¹ = P²（`PmatM_eq_PcycC_sq`），所以這個定理說的是 exp(−θD) = P⁻¹，`CubeGeneratesSu3.exp_theta_Dc` 把同一件事寫成 exp(θD) = P。這和「起」的兩個性質對得上：D 是放大 √3 倍、繞乾坤軸的 90° 旋轉，取 θ 倍再取指數，正好是繞同一軸轉 120°。所以立方體的對稱 P 是 su(3) 裡一個元素生成的，格點上循環方向的連結變數可以直接由 e^(−θD) = P⁻¹ 給出；「合」那個不平坦的場在第二方向用的是半轉 S，不是 D 的指數。

### 轉二：立方體的六個頂點就是 A₂ 的六個根

- **投影**（`QianKunAxis`）：沿乾坤對角線往下看，乾、坤落到原點（`proj_qian`、`proj_kun`），其餘六卦等距排成正六邊形（`hex_equidistant`），P 就是繞這條軸轉 120°（`rotP_order_three`）。
- **對上根**（`RootMatch`）：`adjoint_eigenvalue_is_root` 證這六個頂點正好是對應生成元在伴隨表示下的特徵值，也就是 SU(3) 的根系統 A₂。
- **對上權**（`Weights`）：`tensor_cube_decomposition` 證 3 ⊗ 3 ⊗ 3 的權重分解成 10 + 8 + 8 + 1，`octet_roots_eq_cube_roots` 證八重態的根就是立方體的根。

### 轉三：立方體對稱在 su(3) 上的作用就是 S₄

「承」第 5 步留下一個 24 元群。另一個獨立的檔 `CubeS4` 在四條體對角線上證了 ⟨P, X, T⟩ ≅ S₄（X = diag(1, −1, −1)，T 交換後兩個座標）。037cfbe 新增的 `WeylS4` 把這兩件事接成一件：

1. **立方體對稱 → S₄**：`cubeDiag` 是 48 元立方體群在四條體對角線上的作用。`cubeDiag_surjective` 證它打到全部 24 個置換，`cubeDiag_eq_one_iff` 證只有 ±I 被送到恆等，所以 `cubeSym_quot_mulEquiv_S4` 給出 48 元群模掉 ±I ≅ S₄。
2. **和 su(3) 上的作用同一個核**：`ker_cubeDiag_eq_ker_weylAction` 證對角線作用和 su(3) 上的作用，殺掉的都正好是 ±I。
3. **挑出 ⟨P, X, T⟩**：`cubePXT` 是符號翻轉次數為偶數的那 24 個對稱。`centralNeg_not_mem` 證 −I 不在裡面，`closure_PXT_eq_cubePXT` 證它正是 P、X、T 生成的子群，`mem_cubePXT_iff_mem_G24` 和 `act_vtxList` 證它在頂點與對角線上的作用和 `CubeS4` 的表一字不差。
4. **三個 24 元群是同一個**：`cubePXT_mulEquiv_weylImage` 給出 ⟨P, X, T⟩ ≅ su(3) 上的 24 元像，`cubePXT_mulEquiv_S4` 給出 ⟨P, X, T⟩ ≅ S₄，合起來 `weylImage_mulEquiv_S4` 說 su(3) 上的像就是 S₄；`weylImage_card` 再驗一次個數是 24，`weyl_cube_S4_summary` 把以上收成一條。

這些都是明確寫出來的群同構，不靠任何公理以外的假設。三個轉折之後，立方體不再只是旁邊的類比：它的旋轉是 su(3) 生成的，它的頂點是 su(3) 的根，它的對稱群作用在 su(3) 上恰好是 S₄。

### 轉四：立方體的對稱生成整個 su(3)（主定理）

D 自己只是 su(3) 的一個方向。由 D 造出的 B = i(D² + 2·1) = i(J − 1) 和 D 交換，所以 D 和 B 的李閉包只有二維（`Dc_mul_Bc_comm`）。換成哈密頓量來看，D = −iH，B = −i(H² − 2I)，兩者都來自同一個 H。`CubeGeneratesSu3` 證明補足其餘方向的正是立方體自己的對稱。取四個行列式為 +1 的對角翻號矩陣 Q = diag(q₁, q₂, q₃)（恆等和繞三個座標軸的半圈轉），先共軛、再取李閉包：`cubeLieClosure_eq_su3` 證明八個矩陣 Q D Q⁻¹、Q B Q⁻¹ 的實李閉包就是整個 su(3)。證明是構造性的。

1. (Q X Q⁻¹)ᵢⱼ = qᵢqⱼXᵢⱼ，而四個翻號滿足 q₁q₂q₃ = 1，所以把 Q X Q⁻¹ 乘上 qᵢqⱼ 再對四個翻號取平均，只留下第 ij 與 ji 兩項。
2. 對 D 做，得到三個實反對稱方向 Aᵢⱼ = Eᵢⱼ − Eⱼᵢ（差一個可吸收的正負號）；對 B 做，得到三個純虛對稱方向 Bᵢⱼ = i(Eᵢⱼ + Eⱼᵢ)。
3. [Aᵢⱼ, Bᵢⱼ] = 2i(Eᵢᵢ − Eⱼⱼ) 補上兩個無跡對角方向。

合起來是 3 + 3 + 2 = 8。再接上無條件的 `expSU3_surjective`，`cube_generates_SU3` 把「從立方體到整個 SU(3)」接成完整的鏈：SU(3) 的每個元素，都是立方體共軛的李閉包裡某個 X 的指數。（數值上，只拿 D 對 48 個帶號置換做共軛只張出三維；這一點沒有形式化。）

## 合：收到立方體上的 SU(3) 規範場

**為什麼走這一步。** 一個 Hψ = Eψ 只描述一個地方的三能階系統。要讓整個立方體都參與，就在每條邊上配一個時間演化，也就是一個 SU(3) 的元素；這正是格點規範場的連結變數。走到這裡，立方體從八正道的影子，變成承載 SU(3) 規範場的格點。這一段是前面得到的群結構的一個應用，不屬於生成證明本身。

合的結論是：立方體可以當成格點，上面放 SU(3) 的規範場，而且有一個用立方體自己的對稱做出來、怎麼換規範都去不掉的場。到這一步為止全是數學定理；物理只在最後以一本帳本的形式出現。

### 收束成規範場

- **連續的規範場**（`GaugeTheory`、`QCDKinematics` → `QCDDynamics` → `GaugeGlobal` → `GaugeLocal`）：`Ad_bracketR` 證伴隨作用保持括號，`fieldStrength_gauge_covariant` 證場強對常數規範變換共變，`mc_antiHermitian` 證局部規範變換的 Maurer–Cartan 形式反厄米。
- **立方體當格點**（`LatticeGauge` → `LatticeNonFlat` → `WilsonAction`）：`plaquette_gaugeAct` 證小方塊和樂隨規範變換共軛，`trace_plaquette_gaugeAct` 證它的跡不變，`pureGauge_isFlat` 證純規範聯絡處處平坦。
- **不平凡的場**：`cubeConn_not_flat` 和 `cubeConn_not_pureGauge` 用 P⁻¹ 和 S = diag(1, −1, −1) 在立方體上做一個聯絡，證它在任何規範下都不平坦；`cubeConn_wilsonAction` 算出它的 Wilson 作用是 32。歸一化要說清楚：`wilsonAction` 對 8 個頂點 × 3 個平面求和，也就是每個面以它的四個角為起點各取一項；每面只算一次的標準寫法是 `wilsonActionFaces`，這個場的值是 8（`cubeConn_wilsonActionFaces`），兩個 (0,1) 平面的面各貢獻 4，其餘四面是 0。若滿足 `ReverseInv`（反向邊帶逆元），則同一面四個角點的貢獻相同，「每面算四次」、也就是角點和等於 4 × 每面和就成立。這是充分條件，不是必要條件：`Connection` 把一條稜的兩個方向分開存，型別並不強制這件事，沒有它時同一面四個角的值未必相同，但也可能碰巧相同。例如只讓頂點 1 沿方向 0 的那條反向邊取 P、其餘全取 I，角點和是 12，每面和是 0。一般的四倍關係 `wilsonAction_eq_four_mul_faces` 就以 `ReverseInv` 為前提。`constConn` 不滿足它（`cubeConn_not_reverseInv`），它的 32 和 8 是分別直接算出來的，32 = 4 × 8 在這裡是碰巧成立；滿足它的 `orientedConn` 給出同樣的 8 和 32（`orientedConn_wilsonActionFaces`、`orientedConn_wilsonAction`）。兩種寫法的曲率都來自 P⁻¹ 與 S 不交換。連結變數是這樣來的：循環方向的連結由 e^(−θD) 給出（`PmatM` = P⁻¹，見「轉一」），第二方向取立方體半轉 S = diag(1, −1, −1)。S 不是 D 的指數：e^(tD) 固定乾坤軸，S 會把這條軸移開。
- **往物理的延伸**（`RGBridge`、`CG/*`、`DimensionlessComparison`）：從 `Core` 的八個矩陣算出 C_A/T_F = 6、C_A/C_F = 9/4、3β₀ = 33 − 2n_f。一圈係數 11/3、4/3 是當輸入用的，檔案自己寫明不是立方體定理。

### 用到哪些物理公理

所有數學定理只依賴 Lean 的三個標準公理 `propext`、`Classical.choice`、`Quot.sound`，沒有 `sorry`。專案宣告了 11 條 `axiom`：

- **`PhysicsInputs` 的 8 條**：`pi_holonomy`、`flavor_dictionary`、`born_rule`、`p_wave_phase_space`、`chirality`、`color_factor`、`weak_direction`、`discretization`。只有帳本定理 `physical_ledger` 用到它們，而且只是用「且」把它們接起來，型別都是不透明的 `Prop`，推不出任何數學內容。
- **`AnomalyLedger` 的 3 條**：`family_dictionary`、`chirality_dictionary`、`center_phase_dictionary`，沒有任何定理用到。

`CheckAll.lean` 的 488 條 `#print axioms` 就是這個主張的機器檢查，逐條明細在附錄 C。

### 主張的邊界

README 的「Exact claim boundary」把主張分成三類：

1. **機器驗證過的 11 項**：從 D 搬進 su(3)、exp 無條件滿射、六個頂點是 A₂ 的根、規範共變、立方體上的不平坦聯絡與 Wilson 作用 32（每面算一次是 8）等，逐項列在附錄 C。
2. **條件性或尚未形式化的 8 項**：列在下一節。
3. **只是物理字典、不是定理的**：立方體八個頂點 = 八個膠子、這個 SU(3) = 物理的色群、手徵與粒子指派、量到的耦合常數與質量（每條可證的數學核心與只能靠實驗的部分，兩欄對照在附錄 C）。有因次的數都要一個外部尺度，例如 g_s(M_Z) ≈ 1.2177 是代入的校準值。

所以這個證明合在「一套經過機器驗證的數學結構，加上一本寫明了的物理字典」，不宣稱從立方體推出新物理。

### 可檢驗的預測：這套框架的未來價值

除了機器驗證的數學，這個專案還在 `notes/preregistration/` 事先寫定了幾個微中子混合的數值，也寫好了什麼結果算否證。這是整套框架裡有預測性的部分，也是它未來的價值所在：這些測量可以檢驗本框架採用的混合關係。要注意的是，TM1 本身，以及 P3 的 θ₂₃ = 45°、δ = ±90°，早已出現在 TM1 加 μ–τ 反射對稱的文獻裡，所以實驗吻合能支持這些混合關係，卻不能單靠這些數值辨認出立方體框架。

| 預測 | 數值 | 等哪個實驗 | 出處 |
|---|---|---|---|
| P1：太陽角 | sin²θ₁₂ = 0.3184（帶寬 0.3171–0.3196） | JUNO | `PREREGISTRATION_TM1.md` |
| P2：θ₂₃ 與 δ 的關係 | 一條曲線，例如 sin²θ₂₃ = 0.50 時 δ = 90° 或 270°；在目前 θ₂₃ 的範圍內 CP 必然被破壞 | DUNE、Hyper-K | `PREREGISTRATION_TM1.md` |
| P3：最大 θ₂₃ 與最大 CP 破壞 | sin²θ₂₃ = 1/2，δ = 90° 或 270°（不預測是哪一個） | DUNE、Hyper-K | `PREREGISTRATION_TM1_v2.md` |

**哪些是 Lean 證的，哪些不是。**

- Lean 證的是背後的群論：`CubeS4` 證立方體的 ⟨P, X⟩ ≅ A₄（`act_onto_A4`）、⟨P, X, T⟩ ≅ S₄（`act_onto_S4`），`GA_sub` 證 T 不在 ⟨P, X⟩ 裡。
- `FlavourA4` 補上 TM1 那一步用到的表示論，基底和 repo 一致（P(x, y, z) = (y, z, x)、X = diag(1, −1, −1)、XT(x, y, z) = (x, −z, −y)，由 `P_eq_cube`、`X_eq_cube`、`XT_eq_cube` 對照 `CubeS4` 的頂點表）：3 ⊗ 3 = 1 ⊕ 1′ ⊕ 1″ ⊕ 3_s ⊕ 3_a，單態各出現一次、三重態出現兩次（`tensor_decomposition`、`singletForm_iff`、`tripletMap_iff`），所以完全不變的質量項只有 a₁b₁ + a₂b₂ + a₃b₃（`invariant_form_iff`）；每個 XT 不變的質量矩陣都以 (0, 1, 1) 為本徵向量（`XT_invariant_eigen`），(0, 1, 1) 張出 XT 的整個 −1 本徵空間（`XT_odd_iff`），沿它的單位向量經過 U_ω = V/√3 之後，平方模長是 (2/3, 1/6, 1/6)（`tm1_first_column`）；關係式 (R1) 是 `tm1_sin_sq_theta12`。有兩步仍是輸入：沿 (0, 1, 1) 的質量態是 ν₁（TM1 的選擇），以及帶電輕子的混合是 U_ω（殘餘對稱 ⟨P⟩）。
- 三個數值本身都不是 Lean 定理。TM1 第一直行和關係式 (R1) 現在是 Lean 定理（`FlavourA4`），但代入量到的 θ₁₃ 得到 0.3184，以及 θ₂₃–δ 曲線 (R2)，是登記檔裡用 sympy 符號計算和數值檢查做的；P3 另外加了一條新假設（規則 R：在立方體的基底下，微中子質量矩陣是實數矩陣），由 `wuxing_cp_sign.py` 算出。「這些模式就是物理的味」在 Lean 裡只是不透明的公理 `flavor_dictionary`，推不出任何數字。
- 登記檔引用的 `CG/Flavor.lean`（`tri_bimaximal` 等定理）不在本 repo 裡，所以那幾條正交與三雙最大混合的定理，目前在 repo 裡查不到。

**怎麼判讀實驗結果。** 判準在登記檔裡事先寫好。

- **否證**：已發表的 sin²θ₁₂ 3σ 區間和 [0.3171, 0.3196] 完全不重疊（F1），或 (sin²θ₂₃, δ) 的二維 3σ 允許區域和 TM1 曲線帶完全不相交（F2），TM1 就被否證，P3 也跟著失效。若 3σ 排除 sin²θ₂₃ = 0.5，或 3σ 區域同時不含 (0.5, 90°) 與 (0.5, 270°)（F3a、F3b），P3 被否證。這排除的是「TM1 加規則 R」這整組假設所得的 P3；只有在保留 TM1 和其他建模假設的前提下，才能把失敗歸到規則 R。
- **吻合**：只算支持的證據，不算證實。登記檔寫明，單一結果只能讓預測「繼續存活」；1σ、2σ 的偏離也不算否證。
- **v1 F2 特例的勘誤**：v1 的 F2 特例說，在 sin²θ₂₃ ∈ [0.30, 0.70] 內以 3σ 排除 |sin δ| ≥ 0.89 就算否證。但用檔內自己的 TM1 公式算，sin²θ₁₃ = 0.02195、sin²θ₂₃ = 0.30 時 |sin δ| ≈ 0.28；|sin δ| ≥ 0.89 只在 sin²θ₂₃ 約 0.40–0.60 之間成立。登記檔已凍結不改，勘誤另寫在 [`ERRATUM_TM1_F2.md`](../notes/preregistration/ERRATUM_TM1_F2.md)。判讀時用上面的二維曲線帶判準 F2。

**誠實揭露（摘自登記檔）。** TM1 和 μ–τ 反射對稱在文獻裡已經有人提過（例如 Albright、Rodejohann 2009），這裡新的只是「它們來自立方體上的物件」。P1 是看過數據後，從 TM1、TM2 兩個候選裡選出來的，登記檔自己說只能算半個預測，P2 才是核心。P3 對現有數據不是盲測，只對 DUNE、Hyper-K 和 JUNO 之後的全域擬合是盲測。登記時記下的 JUNO 首次結果是 sin²θ₁₂ = 0.3092 ± 0.0087，和 P1 相差 1.1σ；登記檔估計，若中心值維持在 0.309、誤差縮到約 ±0.0016，F1 會以超過 5σ 成立，這是最早可能出現的判決。

這些預測用到 Lean 以外的假說，所以不改變上面的主張邊界：Lean 驗證的是群結構，預測是建在它上面、交給實驗去判的部分。質子壽命也在等 Hyper-K，但筆記寫明選定標量之前還不能登記，所以不算預先登記的預測。

## 未完成與開放的部分

最大的缺口在連續場論那一端：局部規範共變、從作用量推出楊–米爾斯方程、量子化都還沒有。數學骨架那一端只剩幾個「和 Mathlib 接軌」的工作。

### README 列的條件性或尚未形式化項目

1. ℚ³ = ker D ⊕ im D（維度 1 + 2）：`Core` 只證了整數版的核、像、交集，沒有證有理數的直和。
2. 手建的帶號置換群和 Mathlib 意義下的 A₂ 根系統沒有接上；`RootMatch` 證了六個頂點是六個根，但沒用 Mathlib 的根系統 API。
3. 局部規範變換的 Maurer–Cartan 形式無跡：要靠 Jacobi 公式，而 Mathlib v4.16.0 沒有行列式的導數，目前當假設帶著。
4. 場強的局部（隨點變化）規範共變：齊次部分已在 `GaugeGlobal`，剩下非齊次餘項與 Maurer–Cartan 項的抵消。
5. SU(3) 的光滑流形 `LieGroup` 實例。
6. 把 [P₁, H_u] = [P₁, H_d] = 0 連到區塊 CKM 矩陣的味對齊定理。
7. 每個 CKM 界的實驗來源與誤差建模。
8. 作用量泛函與變分推導：楊–米爾斯方程現在是當「殘差」寫下來的，不是從時空積分的作用量推出的。

### QCD 那一端還缺的（README 的 QCD scope）

主叢、閔可夫斯基度規、γ 矩陣的 Clifford 關係（`DiracEquation` 目前接受任意四個矩陣；`Clifford` 只給了一組歐氏的例子）、變分推導、Grassmann 場、規範固定與鬼場、量子化、重整化、禁閉、強子譜。README 解釋了為什麼連續端停在這裡：時空取 `Fin 4 → ℝ` 是可縮的，上面的主叢都是平凡的，而 Mathlib 沒有主叢和特徵類；所以改走格點，在格點上「不平凡」是可以判定的有限命題。

### 讀原始碼看到的缺口

- **S₄ 兩處已經接起來（037cfbe）**：先前 `WeylReal` 只證了 su(3) 上的像有 24 個元素，`CubeS4` 另外證了 ⟨P, X, T⟩ ≅ S₄，兩者互不 import。新的 `WeylS4` 同時 import 兩者，證明這兩個 24 元群和 S₄ 是同一個群（見「轉」）。
- **易經支線與 SU(3) 主線是兩套結構**：`D_not_group_hom` 證 D 會破壞 (ℤ₂)³ 的群結構，`PhysicsInputs` 的說明稱為「同一組八個點上兩個完整而不相交的結構」。`DaguaCube` 仍完全獨立。
- **README 還有未填的佔位符**：Build status、Building、Checking axioms、Repository layout、Citation 幾處還留著 `TODO`（例如「XX modules, XXXX build jobs」）。「Status of extensions」表也還寫著「computed, to be formalized」，其實 β₀ 的群因子（`RGBridge`）和 6n_Q + 2n_L = 12（`AnomalyLedger.family_split_unique`）已經形式化了。
- **repo 裡的雜項**：幾個 `.zip` 壓縮檔、`CubeToSU3.lean.bak`、建置日誌也在版本庫裡，不影響證明。

### 筆記裡的開放問題（`notes/OPEN_ITEMS.md`）

- **等數據（這套框架的預測性內容）**：預先登記的 sin²θ₁₂ = 0.3184（等 JUNO）、sin²θ₂₃ = 1/2 與 δ = 90° 或 270°（等 DUNE、Hyper-K）。這是專案未來的價值所在，也是可以被實驗否證的部分，見「可檢驗的預測」。質子壽命也在等 Hyper-K，但選定標量之前還不能登記。
- **要新假設、不是補算的**：五行或大卦接到可觀測量（大卦在字典裡只剩六爻奇偶）、為什麼保留「權那一行」、是什麼打破「輕子是第四色」等。
- **找不到的原檔**：預先登記提到的 `Flavor.lean`、`Generations.lean`、`T_not_mem` 不在 repo 裡。

## 附錄 A：模組依賴圖

```mermaid
flowchart TB
  subgraph MAIN["主線：整數矩陣 D → su(3) → SU(3) → 格點規範"]
    direction TB
    Core --> CompactSU3 --> CompactSU3Real --> SU3Group --> SU3Global
    Core --> CrossProduct
    Core --> WeightFlow
    Core --> RGBridge
    CompactSU3 --> Weyl --> WeylReal
    CompactSU3Real --> WeylReal
    SU3Global --> SU3Surjectivity --> SU3SpectralStages["SU3SpectralStage1…5"]
    SU3Global --> GaugeTheory --> GaugeGlobal
    SU3Global --> QCDKinematics --> QCDDynamics --> GaugeGlobal
    QCDDynamics --> Clifford
    QCDDynamics --> DimensionlessComparison
    GaugeGlobal --> GaugeLocal --> LatticeGauge --> LatticeNonFlat
    LatticeNonFlat --> WilsonAction
    LatticeNonFlat --> LinkFromD --> ExpStage1 --> ExpStage2
  end
  subgraph CUBE["旁支：建在 Cube 上"]
    direction TB
    Cube --> QianKunAxis --> RootMatch --> Weights
    RootMatch --> CubeInD --> CubeInDSpectrum
    QianKunAxis --> AnomalyLedger
    Cube --> Hexagon
    Cube --> CubeQubits
    Cube --> ClosedWalks
    Cube --> Flavour
    Cube --> CubeFlavourNoGo
    Cube --> Rejected
    Cube --> YouNian --> YouNianGray --> Hexagram --> Hexagram64 --> JingFang
    YouNianGray --> YouNianThreeSystems
  end
  subgraph S4["S₄ 連結"]
    WeylS4
  end
  subgraph IND["獨立模組（不 import 專案其他檔）"]
    CG["CG/*（11 個檔）"]
    DaguaCube
    CubeS4
    FlyingStar
    MesonNonet
    RingNine
    RootCycle
    Anomalies
    PhysicsInputs
  end
  Core --> Cube
  CrossProduct --> YouNian
  CrossProduct --> CubeInD
  LinkFromD --> CubeInDSpectrum
  CubeInDSpectrum --> CubeGeneratesSu3
  ExpStage2 --> CubeGeneratesSu3
  SU3SpectralStages --> CubeGeneratesSu3
  ClosedWalks --> Rejected
  Anomalies --> Rejected
  WeylReal --> WeylS4
  CubeS4 --> WeylS4
```

箭頭表示 import（依 e433a3c 各檔的 `import` 行畫出）。「主線」是通往 SU(3) 與格點規範的那一串；「旁支」都建在 `Cube` 上，主線不用它們，只有下面說的 `CubeGeneratesSu3` 經 `CubeInDSpectrum` 接到旁支；「獨立模組」各自單獨成立。`WeylS4` 同時接 `WeylReal` 和 `CubeS4`，就是「轉三」把兩個 24 元群證成同一個 S₄ 的地方。`CubeGeneratesSu3` 同時接旁支的 `CubeInDSpectrum` 和主線的 `ExpStage2`、`SU3SpectralStage5`，就是「轉四」用立方體的對稱生成整個 su(3) 的地方。

## 附錄 B：逐模組的主要定理

下面每個定理名稱都在原始碼裡逐一找過。每張表依主線的層次排列；同一層裡「角色」相同，所以寫在小標題上。

### 第一層：整數核心（只用 Lean 核心）

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `Core` | `D_squared`、`E01_E12`、`integral_kernel_image_structure` | D² = −3I + J；根鏈 [E₀₁, E₁₂] = E₀₂；D 的核是 (a, a, a)、像是座標和為零的向量、兩者只交於零 |
| `Cube` | `P_cubed`、`D_eq_P_sub_P_sq`、`cube_index_zero` | P³ = I；D = P − P²；立方體跳躍算子的核是零，所以它的「手徵指標」為零 |
| `CrossProduct` | `D_is_cross`、`D_squared_from_cross` | Dv = v × (1, 1, 1)，D² 的公式也能從外積重新推出 |
| `WeightFlow` | `D_eq_P_sub_P2`、`D_weight_is_root_zhen` 等六條、`petrie_period_six` | 把 D 當流 dv/dt = Dv 作用在權上，D 把每個權送到一個根（震、坎、艮、巽、離、兌各一條） |
| `RGBridge` | `killing_eq_six_trace`、`CA_over_CF`、`beta0Times3_formula`、`asymptotic_freedom_iff`、`shear_inverse_linear` | Killing 形式 = 6 × 跡形式；C_A/C_F = 9/4；3β₀ = 33 − 2n_f；漸近自由 ⟺ n_f ≤ 16；一圈跑動下 1/y 對流參數線性 |

### 第二、三層：su(3) 與 SU(3)（Mathlib）

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `CompactSU3` | `compactMatrix_mem_su3`、`Dg_eq_image_of_core_D`、`no_phi_is_lie_hom` | 在高斯整數上建出 su(3) 的格點；整數 D 原樣搬進來；並證明某些看似自然的對應不是李同態 |
| `CompactSU3Real` | `coeffLinearMap_injective`、`coeffLinearMap_surjective`、`bracketR_mem`、`integer_adD_scalar_extension` | 八個實座標 ≅ su(3)；括號封閉；整數層與實數層的 ad D 一致 |
| `Weyl`、`WeylReal` | `cubeActR_bracket`、`actionKernel_eq`、`cube_48_kernel_2_image_24` | 立方體 48 元對稱群作用在 su(3) 上保持括號；核是 {I, −I}，像有 24 個元素 |
| `WeylS4` | `cubeDiag_surjective`、`cubeSym_quot_mulEquiv_S4`、`closure_PXT_eq_cubePXT`、`weylImage_mulEquiv_S4`、`weyl_cube_S4_summary` | 立方體對稱在四條體對角線上的作用打滿 S₄、核是 ±I；su(3) 上的 24 元像、⟨P, X, T⟩、S₄ 三者是同一個群（037cfbe 新增） |
| `SU3Group`、`SU3Global` | `exp_mem_SU3`、`continuous_expSU3`、`finrank_su3R` | exp 把 su(3) 送進 SU(3)，而且連續；su(3) 是 8 維 |
| `SU3Surjectivity` | `expSU3_surjective_of_unitarySpectralTheorem3` | 只要 3×3 么正矩陣能對角化，exp 就是滿射（條件版） |
| `SU3SpectralStage1`…`5` | `cayley_isHermitian`、`cayley_recover`、`unitarySpectralTheorem3`、`expSU3_surjective` | 用 Cayley 變換自己證出么正矩陣的譜定理，exp : su(3) → SU(3) 無條件滿射 |

### 立方體與主線的橋：根、權、表示

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `QianKunAxis` | `proj_kun`、`proj_qian`、`hex_equidistant`、`rotP_order_three`、`D_is_cross_with_axis` | 沿乾坤軸投影：乾、坤落到原點，其餘六卦成正六邊形；P 是繞這條軸轉 120° |
| `RootMatch` | `adjoint_eigenvalue_is_root`、`rootOf_injective_off_axis`、`stabiliser_fixes_axis` | 六個非軸頂點是六個生成元的伴隨特徵值，也就是 A₂ 的六個根；軸的穩定子像 Weyl 群那樣作用 |
| `CubeInD` | `D_eq_crossMat_kun`、`D_eq_P_sub_transpose`、`D_vtx_eq_zero_iff`、`D_vtx_eq_two_rootOf`、`cube_in_D` | 主線的 D 就是和坤頂點的外積矩陣（D v = v × (1, 1, 1)）；它只把乾、坤送到零，其他六個頂點送到 A₂ 根的兩倍 |
| `CubeInDSpectrum` | `H_isHermitian`、`D_mulVec_cube_root`、`H_spectrum` | H = iD 是厄米矩陣；乾坤軸 (1, 1, 1) 能量為 0，傅立葉模 (1, ω, ω²)、(1, ω², ω) 能量為 −√3、+√3（數學對應，不是物理主張） |
| `CubeQubits` | `A_eq_three_qubit_X`、`A_walsh_eigen`、`energy_multiplicities` | 頂點本身當基底態：立方體鄰接矩陣（一次翻一爻）= 三位元的 X₁ + X₂ + X₃，能量 3、1、−1、−3，重數 1、3、3、1（數學對應，不是物理主張） |
| `CubeGeneratesSu3` | `cubeLieClosure_eq_su3`、`cube_generates_SU3`、`exp_theta_Dc` | Q D Q⁻¹ 與 Q B Q⁻¹（B = i(D² + 2·1)，Q 為四個行列式 +1 的翻號）的實李閉包就是整個 su(3)；接上 `expSU3_surjective`，SU(3) 每個元素都是這種元素的指數；exp(θD) = P，P(x, y, z) = (y, z, x) |
| `Weights` | `tensor_cube_decomposition`、`octet_roots_eq_cube_roots` | 3 ⊗ 3 ⊗ 3 的權重分解成 10 + 8 + 8 + 1；八重態的根就是立方體的根 |

### 規範場與 QCD 方程

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `GaugeTheory` | `Ad_mul`、`Ad_bracketR` | 伴隨作用是同態，並保持括號 |
| `QCDKinematics` | `fieldStrength_mem_su3`、`yangMillsDensity_nonneg` | 場強落在 su(3)；楊–米爾斯密度非負（單位耦合） |
| `QCDDynamics` | `fieldStrengthG_sub_naive`、`yangMillsDensityG_nonneg` | 加入耦合 g_s 後，場強和單位耦合版本只差 (g_s − 1)[A_μ, A_ν] |
| `Clifford` | `euclideanGamma_isClifford`、`isDiracProblem_euclideanGamma` | 給出一組滿足歐氏 Clifford 關係的 γ 矩陣 |
| `DimensionlessComparison` | `recover_naiveRHS`、`gS_MZ_central_sq_gt_one`、`calibrated_fieldStrength_gap` | 乘一個常數只改時鐘；但 g_s 改變 dA 和 [A, A] 的相對係數，代入 PDG 的 α_s 後差距是確切的恆等式 |
| `GaugeGlobal` | `fieldStrength_gauge_covariant`、`fieldStrengthG_gauge_covariant` | 場強對常數規範變換共變 |
| `GaugeLocal` | `mc_antiHermitian`、`mc_mem` | 局部規範變換的 Maurer–Cartan 形式反厄米；落在 su(3) 這一步帶著「無跡」假設 |

### 立方體當格點

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `LatticeGauge` | `plaquette_gaugeAct`、`trace_plaquette_gaugeAct`、`pureGauge_isFlat`、`isFlat_gaugeAct`、`gaugeAct_reverseInv` | 小方塊和樂隨規範共軛，跡不變；純規範聯絡平坦；平坦性是規範不變的；「反向邊帶逆元」是謂詞 `ReverseInv`，型別不強制，規範變換保持它 |
| `LatticeNonFlat` | `cubeConn_not_flat`、`cubeConn_not_pureGauge`、`Prot_Sflip_ne` | 用 P⁻¹ 和 S = diag(1, −1, −1) 做的常數聯絡不平坦，在任何規範下都不是純規範 |
| `WilsonAction` | `wilsonAction_gaugeAct`、`wilsonAction_of_flat`、`cubeConn_wilsonAction`、`wilsonAction_eq_four_mul_faces`、`cubeConn_wilsonActionFaces` | Wilson 作用規範不變、平坦時為零；上述聯絡的作用按角點求和 = 32，每面算一次 = 8；若滿足 `ReverseInv`，則「角點和 = 4 × 每面和」 |
| `LinkFromD`、`ExpStage1`、`ExpStage2` | `DmatM_antiHermitian`、`DmatM_cube_eq`、`exp_theta_DmatM` | `DmatM`（= −D）反厄米、`DmatM`³ = −3·`DmatM`；exp(θ·DmatM) = PmatM = P⁻¹，也就是 exp(θD) = P，θ = 2π/(3√3) |

### 檢驗、否定與帳本（多數建在 `Cube` 上；`Anomalies` 不 import 專案其他檔）

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `Hexagon` | `hex_candidate_differs` | 一個無因次候選值在立方體上是 216、在六邊形上是 48，所以它只屬於立方體 |
| `ClosedWalks` | `kurtosis_is_seven_thirds`、`dimension_unique` | 閉路徑計數給出峰度 7/3；由此反推的維度唯一是 3 |
| `Flavour` | `every_admissible_matrix_is_nonblock`、`ckm_dataset_decisively_nonblock` | 落在實驗下界以上的每一個 CKM 量值矩陣都不是區塊對角 |
| `CubeFlavourNoGo` | `S4_commutant_scalar`、`invariant_forces_degeneracy` | 在立方體自己的 S₄（三維不可約表示）下不變的質量矩陣只能是純量，三代質量全部相同（no-go） |
| `Rejected` | `candidate_has_weight_two`、`chirality_from_phases_rejected`、`ledger_size` | 記下被否決的候選與原因，例如某個有因次比值有權重 2、不是尺度不變 |
| `Anomalies` | `all_anomalies_vanish`、`two_plus_one_forced` | 指定的費米子表反常全消；反常條件逼出「兩族一邊、一族另一邊」 |
| `AnomalyLedger` | `xQ_spectrum_unique`、`family_split_unique`、`anomalies_all_vanish`、`colour_vector_like`、`xCubed_by_family` | X_Q 的譜被逼成 (−1/3, −1/3, 2/3)；2 + 1 是唯一無反常的分法；15 個場的六項反常全為零 |

### 易經支線（建在 `Cube` 上）

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `YouNian` | `dy_is_xor`、`auspicious_subgroup`、`dyCycle_is_hamiltonian`、`D_not_group_hom` | 遊年表就是 (ℤ₂)³ 的 XOR 乘法表；吉方是指數 2 的子群；遊年星序是立方體上的漢米爾頓圈；D 會破壞這個群結構 |
| `YouNianGray`、`YouNianThreeSystems` | `dyTable_eq_grayRank`、`phi_order_four`、`dimu_is_tianfu_reversed` | 遊年順序是格雷碼；三套遊年系統彼此是反轉或鏡像 |
| `Hexagram`、`Hexagram64` | `auspicious_hexagram_subgroup`、`thirtysix_palaces`、`degree_six` | 32 個吉卦構成指數 2 的子群；56 個非自綜卦加 8 個自綜卦得 36 宮 |
| `JingFang` | `kernel_eq_pureHex`、`all64_covers`、`step_gui_hun` | 京房八宮：δ 的核恰好是八個純卦；八宮排列恰好走遍 64 卦；遊魂到歸魂那一步一次變三爻 |

### 獨立模組（不 import 專案其他檔）

| 模組 | 代表定理 | 白話陳述 |
| --- | --- | --- |
| `CG/Convention`、`Fundamental` | `eps_cyclic`、`anti_is_3bar_offdiag`、`completeness` | ε 張量的約定；反對稱組合按 3̄ 變換；3 ⊗ 3 完備分解 |
| `CG/Baryon`、`Meson` | `completeness3`、`sing_invariant_offdiag`、`meson_completeness`、`oct_invariant` | 3 ⊗ 3 ⊗ 3 = 10 ⊕ 8_S ⊕ 8_A ⊕ 1；3 ⊗ 3̄ = 8 ⊕ 1，單態不變 |
| `CG/Gluons` | `no_ninth_gluon`、`gluon_completeness`、`colour_unbroken` | 單位矩陣不是無跡的，所以只有 8 個膠子；色對稱精確不破 |
| `CG/BCJ`、`NonlinearColour` | `jacobi`、`colour_structures_two`、`f3_identity_decouples`、`quartic_is_glued` | 雅可比恆等式；四膠子色因子是兩個三膠子頂點黏起來；色單態方向和每個膠子頂點脫鉤 |
| `CG/ColourFactors` | `fundamental_casimir`、`adjoint_casimir`、`b0_positive_iff` | C_F、C_A、T_F 的值，β₀ > 0 ⟺ n_f ≤ 16 |
| `CG/SpringRing`、`HuckelRing` | `broken_mode_split`、`degenerate_iff_beta_zero` | 三環彈簧：簡併的本徵值 3 在微擾下線性分裂成 3 和 3 + 2e；休克爾環的類比 |
| `CG/LatticeLaplacian` | `laplacian_eigen`、`spectrum_multiplicities` | 立方體圖 Q₃ 的拉普拉斯本徵值 0、2、4、6，重數 1、3、3、1 |
| `DaguaCube` | `pub_matches`、`he_shi`、`yuan_parity`、`shells`、`circ_opposite`、`compl_exactly_512`、`xor_layers`、`zong_not_xor` | 卦運 = N(上卦 XOR 下卦) 與公開分運表 64 卦全符；合十、上下元 = 奇偶；與對角子群互補的子空間恰好 512 個；只有 XOR 乾把 3 與 3̄ 整層互換；綜卦不是 XOR |
| `CubeS4` | `respects_cuo`、`act_hom`、`act_injective`、`act_onto_S4`、`act_onto_A4`、`iso_summary` | 群作用在四條體對角線上：⟨P, X⟩ 一一對應 12 個偶置換（≅ A₄），⟨P, X, T⟩ 一一對應全部 24 個置換（≅ S₄），不用到群的分類定理 |
| `FlavourA4` | `tensor_decomposition`、`singletForm_iff`、`tripletMap_iff`、`commutant_PX`、`XT_invariant_eigen`、`tm1_first_column`、`flavour_step_summary` | 立方體 A₄ 的 3 ⊗ 3 分解成 1 ⊕ 1′ ⊕ 1″ ⊕ 3 ⊕ 3；每個 XT 不變的質量矩陣都以 (0, 1, 1) 為本徵向量，U_ω†(0, 1, 1)/√2 的平方模長是 (2/3, 1/6, 1/6)，即 TM1 第一直行（數學對應，不是物理主張） |
| `FlyingStar` | `nonagon_iff`、`xia_144`、`xia_not_closed`、`xia_generates`、`occ_formula`、`shared_only_two`、`keep_heshi`、`tau_not_move`、`ti_generates` | 飛星的飛法就是 D₉；216 張下卦盤只有 144 種組合，不成群但生成 D₉ × D₉ 的全部 324 個；組合數 = 9σ + 9δ − σδ；和立方體共有的動作只有不動和合十（錯卦）；替卦的換星不是群的動作（只談排列，不涉及吉凶） |
| `MesonNonet` | `six`、`table_forced`、`heshi_is_anti`、`any_labels`、`center_mismatch` | D 把六個非軸卦送到外圈六個介子權的兩倍，合十對應反粒子；中間三個對不上（權的形式對應，不是物理主張） |
| `RingNine` | `sum_lift`、`dif_lift`、`complete`、`coincide_sum`、`coincide_dif`、`others_vanish` | 三格環 P + P² 與 D = P − P² 的能階原封不動地在九格環裡，恰好是 m = 0、±3；其餘六個波壓成三組後為 0（數學對應，不是物理主張） |
| `RootCycle` | `root_step`、`s_mul`、`s_fixed`、`roots_three`、`aut_exact`、`pow_add` | 九格環獨有的三個能階是 E³ − 3E + 1 = 0 的根，E ↦ E² − 2 讓它們輪換一圈；ℤ[E] 上保持加法、乘法和 1 的換法恰好三個，就是三格輪換 |
| `PhysicsInputs` | `physical_ledger` | 把 8 條物理公理收成一張帳本（下一節） |

## 附錄 C：公理稽核與主張邊界明細

所有數學定理只依賴 Lean 的三個標準公理 `propext`、`Classical.choice`、`Quot.sound`；專案自己宣告的 11 條 `axiom` 只有 `physical_ledger` 這一條帳本定理用到，而且只用到其中 8 條。

- **沒有的東西**：原始碼裡沒有可執行的 `sorry`、`admit`、`native_decide`（以 grep 查過，出現的都是註解）。根目錄的 `ProbeExp*.lean` 是除錯用檔，根檔特意不 import 它們。
- **更少公理的部分**：只用 Lean 核心的檔（`Core`、`RGBridge`、`CG/*`、`DaguaCube`、`CubeS4` 等）全部用 `decide`、`omega` 在核心裡跑完。`CheckAll.lean` 的說明寫 CG 層最多用到 `propext`、`Quot.sound`，`DaguaCube.lean` 的說明寫它只用到 `propext`。
- **條件版定理**：`mc_mem` 把「Maurer–Cartan 形式無跡」當結構裡的一個欄位（`G.traceless`）帶著走，不是公理，但也還沒證。

### 11 條物理公理

| 公理 | 檔案 | 內容 | 被誰用到 |
| --- | --- | --- | --- |
| `pi_holonomy` | `PhysicsInputs` | 所選面的和樂是 π（幾何量子化） | `physical_ledger` |
| `flavor_dictionary` | `PhysicsInputs` | 所選模式對應物理味 | `physical_ledger` |
| `born_rule` | `PhysicsInputs` | 機率 = 振幅的模平方 | `physical_ledger` |
| `p_wave_phase_space` | `PhysicsInputs` | 相關分寬度帶 p³ 因子 | `physical_ledger` |
| `chirality` | `PhysicsInputs` | 洛侖茲手徵存在，味三重態放在左手場（`cube_index_zero` 證明它推不出來） | `physical_ledger` |
| `color_factor` | `PhysicsInputs` | SU(3)_c 色因子是另外的輸入；立方體只給一個 A₂ | `physical_ledger` |
| `weak_direction` | `PhysicsInputs` | 從三個等價的 A₁ 子系統選一個當弱方向（S₃ 破成 ℤ₂） | `physical_ledger` |
| `discretization` | `PhysicsInputs` | 從繞軸的連續旋轉選出 120°、也就是選立方體八個角 | `physical_ledger` |
| `family_dictionary` | `AnomalyLedger` | 立方體三個座標方向讀成三族費米子 | 沒有 |
| `chirality_dictionary` | `AnomalyLedger` | Γ□ = P₂ − P₁ 的正負號選 3_L 或 3̄_L | 沒有 |
| `center_phase_dictionary` | `AnomalyLedger` | 兩個重合中心的相對相位留成 U(1)_X | 沒有 |

`physical_ledger` 只是把 8 條公理用「且」接起來的帳本，讓 `#print axioms` 一次列出它們；公理的型別都是不透明的 `Prop`，沒有任何數學內容可以從它們推出來。`AnomalyLedger` 的 3 條沒有被任何定理用到。037cfbe 也把 `CheckAll.lean` 開頭的說明改對了：只有 `physical_ledger` 依賴 `PhysicsInputs` 的 8 條，`AnomalyLedger` 的 3 條（合計 11 條宣告）不應出現在任何一行。

### README 的 claim boundary

README 的「Exact claim boundary」把主張分成三類。

**機器驗證過的（11 項）**

1. 原本的整數 D 原封不動搬進高斯整數格點。
2. 3×3 反厄米無跡複矩陣的實向量空間和八個實座標線性等價。
3. 交換子在這個空間裡封閉。
4. 它的元素取指數是特殊么正矩陣。
5. 宣告的有限帶號置換作用保持括號。
6. 指定的反常表和 CKM 表滿足編碼的整數主張。
7. exp : su(3) → SU(3) 無條件滿射，所需的么正譜定理是在這裡證的，不是假設的。D 與 i(J − 1) 經立方體四個翻號共軛後的實李閉包就是整個 su(3)，所以 SU(3) 的每個元素都是由立方體生成的元素的指數。
8. 立方體六個非軸頂點在「各是對應生成元的伴隨特徵值」的意義下就是 A₂ 的六個根。
9. 場強對常數規範變換共變；局部規範變換的 Maurer–Cartan 形式反厄米。
10. 立方體當格點時：和樂隨規範共軛、純規範聯絡平坦，並且有一個用立方體自己對稱建的、在任何規範下都不平坦的聯絡。
11. 這個聯絡的 Wilson 作用在每個面的四個角各算一次時是 32，每面算一次是 8；是規範不變的實數，換框架也降不下來。

**條件性或尚未形式化的（8 項）**：見正文「未完成與開放的部分」。

**只是物理字典、不是定理的：可證的部分與只能靠實驗的部分**

README 列的四條物理字典，每一條都拆成兩半：左欄是 Lean 已經證了的數學，右欄是「這個數學物件就是現實裡的那個東西」的對應，只能由實驗檢驗。

| 可證的數學核心（Lean 已證） | 只能由實驗檢驗的物理對應 |
| --- | --- |
| 六個非軸頂點經 D 送到 A₂ 的六個根，而且正是對應生成元的伴隨特徵值（`RootMatch.adjoint_eigenvalue_is_root`）；乾、坤兩個軸頂點被送到零向量，配的生成元也是零矩陣（`rootOf_axis`、`genOf`）。`Weights` 把八重態的權寫成六個根加兩次零權（`tensor_cube_decomposition`、`octet_roots_eq_cube_roots`）。沒有定理把乾、坤各自配到一個 Cartan 生成元，只有 `LatticeGauge` 的註解說乾坤軸「挑出一個 Cartan 方向」。 | **八個頂點 = 八個膠子**：頂點是幾何點，膠子是實驗裡的粒子，兩者相等是詮釋。 |
| `SU3` 在 Lean 裡直接定義成 Mathlib 的 `specialUnitaryGroup (Fin 3) ℂ`（`SU3Group`）；由 D 建出的 su(3) 是 8 維實李代數（`finrank_su3R`），取指數打滿 SU(3)（`expSU3_surjective`）。 | **這個 SU(3) = 自然界的色群**：要靠實驗，例如強子都是色單態、R 比值裡的色數 3。`PhysicsInputs` 的 `color_factor` 另外寫明：立方體只給一個 A₂，色群 SU(3)_c 是另外加的輸入。 |
| 條件句：取定 331 型模型的候選費米子內容後，五項規範反常和重力反常都等於零（`Anomalies.all_anomalies_vanish`）；X_Q 的譜被逼成 (−1/3, −1/3, 2/3)（`xQ_spectrum_unique`）；6n_Q + 2n_L = 12 只有兩組解（`family_split_unique`）。反方向也證了：立方體上跳躍算子的指標是 0，任何相位都做不出手徵（`Cube.cube_index_zero`）。 | **洛侖茲手徵、弱方向、粒子指派、331 模型的 β**：建模選擇。手徵由 `chirality` 公理放進來；弱方向由 `weak_direction`，它的說明寫三個 A₁ 子系統幾何上等價，挑哪一個不由立方體決定；粒子指派由 `flavor_dictionary` 和 `AnomalyLedger` 的三條字典公理。`Anomalies` 自己註明，反常相消只對手徵理論有約束，所以這些定理以手徵輸入為前提。 |
| 公式之間的關係：C_A/T_F = 6（`RGBridge.CA_over_TF_eq`）、3β₀ = 33 − 2n_f（`beta0Times3_formula`）、漸近自由恰好在 n_f ≤ 16（`asymptotic_freedom_iff`）；代入輸入後的算術，例如 g_s(M_Z)² > 1（`DimensionlessComparison.gS_MZ_central_sq_gt_one`）。 | **量到的耦合常數、質量、尺度設定**：α_s(M_Z) = 0.118 這類數是代入的實驗中心值；有因次的數至少要一個外部尺度。 |

右欄這一層本來就不能在 Lean 裡證明：它們不是數學命題，而是在說數學物件和實驗世界的對應，Lean 只能證數學物件之間的關係。專案的處理方式是把這些對應宣告成型別不透明的公理（`PhysicsInputs` 的 8 條只進 `physical_ledger` 這本帳，`AnomalyLedger` 的 3 條沒有定理用到），再用 README 的 claim boundary 寫明界線；左欄則全部機器驗證，只依賴 Lean 的三個標準公理。

README 另外強調：有限組合結構只能給無因次比值，任何有因次的數都至少要一個外部尺度。`DimensionlessComparison` 裡 g_s(M_Z) ≈ 1.2177 是代入的 PDG 校準值，不是立方體的定理。

來源：專案的 [README](../README.md)、[`CheckAll.lean`](../CheckAll.lean) 與 [`CubeToSU3/`](../CubeToSU3/) 底下各模組原始碼（commit e433a3c）。

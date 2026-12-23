# 群論與真實物理的對接 / 對齊

[English](PHYSICS_ALIGNMENT.en.md) · 繁體中文

**物理推導與群論：兩條線怎麼接起來。** 薛丁格方程、楊–米爾斯方程、味的質量矩陣，各自從力學推出來，再看群論怎麼把它們壓成幾個係數。

> 這份文件是 2026 年 12 月 23 日講義《物理與群論兩條線》的 repo 版，接在[證明綱領](PROOF_OUTLINE.zh-TW.md)之後讀。綱領說明 Lean 證了什麼；這份說明那些群論結構在真實物理裡對到什麼、哪裡只是假設或擬合。英文版是同一份內容的翻譯。

## 前言：為什麼要分成兩條線

很多學生學群論時，看到的是表示、特徵標、張量積分解，卻不知道這些東西和「球為什麼往下掉」有什麼關係；學力學和量子力學時，又把方程當成天上掉下來的，不知道群論在裡面做了什麼。結果兩邊都落空。

這份講義把兩件事拆開來講，再接起來。

- **物理線**回答「東西為什麼這樣動」。出發點是實驗事實和力學原理：牛頓定律、最小作用量、能量與頻率的關係、勞侖茲力。它給出方程，方程裡有帶單位的量：質量、電荷、耦合強度。
- **群論線**回答「哪些式子是被允許的」。出發點是對稱：換個角度、換個標記、換個相位之後，物理看起來一樣。它不含任何力或單位，只說哪些項可以出現、它們之間的比值是多少。
- **接點**：物理線推出的方程，最後都可以寫成「幾個不變的結構，各乘一個係數」。

```math
\mathcal{L} = c_1 I_1 + c_2 I_2 + \cdots + c_n I_n
```

群論決定 $`I_1,\dots,I_n`$ 是哪些、一共有幾個；物理線解釋每個 $`c_k`$ 是什麼意思（質量、跳躍強度、耦合常數）；實驗決定 $`c_k`$ 的數值。係數定完以後，模型對觀測量還留下的限制，就是可以拿去檢驗的預言。

常有人說群論像是一種西方數學與物理的玄學，這個講法有它的道理：群論線本身確實不碰力、不碰單位，只談「變換之後不變」。但正因為如此，它不會自己生出數字。它像一本規則書，告訴你棋盤上哪些走法合法；物理線像下棋的人，決定實際怎麼走、走多遠。只看規則書看不到棋局，只看棋局又不懂為什麼有些走法從來沒人走。兩條線互相需要，這份講義要讓你看見它們在哪裡接上。

本講義沿用作者另一份筆記 DYNAMICS_STEP2（不在本 repo）的標記：

- 【推導】只用群和方程算出來的。
- 【假設】另外加的條件，文獻或筆記提出，不是立方體推出來的。
- 【擬合】用實驗值定出的係數。
- 【輸入】直接代入的實驗值。

文中的 Lean 定理名稱都出自本 repo 的檔案；數值和「腳本驗過」的檢查出自 dynamics_step2.py 的輸出，這支腳本不在本 repo。標了 Lean 定理名稱的敘述是 Lean 已驗證的數學；其他標【推導】的步驟是手算或腳本檢查，不是 Lean 定理。物理上的對應（這些立方體物件就是物理的色與味）在 repo 裡是明列的假設，不是定理。

### 兩條線的地圖

| | 物理線 | 群論線 | 接點：係數 |
|:--|:--|:--|:--|
| 能階 | 古典能量，加上德布羅意、普朗克關係，得到薛丁格方程，再離散成三格點環 | $`Z_3`$ 循環對稱，$`[H,P]=0`$ | $`H = a\,\mathbb{1} + bP + \overline{b} P^2`$，3 個實係數；立方體的 $`H=i\cdot D`$ 只剩 1 個 |
| 色 | 勞侖茲力，推出最小耦合與局部相位不變，再到馬克士威、楊–米爾斯；量子修正給出跑動 | SU(3) 規範對稱，膠子在伴隨表示 **8** | 純膠子取 $`\theta_{\mathrm{YM}} = 0`$ 時只剩 1 個耦合 $`g`$；$`\beta_0`$ 裡的群因子是純數 |
| 味 | 質量項變成質量矩陣，對角化得到混合矩陣與微中子振盪；係數有跑動 ODE | $`A_4`$、$`S_4`$ 與殘餘對稱 $`\langle P\rangle`$、$`\langle XT\rangle`$ | 給定 $`\theta_{13}`$ 後，混合角還剩 1 個連續自由度（$`\theta_{23}`$ 與 $`\delta`$ 沿一條曲線）；質量要另選質量項 |

## 第一章　兩條線共同的工具

### 1A　物理線的共同工具：作用量與 Euler–Lagrange

物理線幾乎所有方程都從同一個做法出發。先寫出拉格朗日量 $`L = T - V`$（動能減位能），再要求作用量

```math
S = \int L(q, \dot q, t)\, dt
```

在真實路徑上取極值，$`\delta S = 0`$。對路徑做微小變動並分部積分，就得到 Euler–Lagrange 方程：

```math
\frac{d}{dt}\frac{\partial L}{\partial \dot q} - \frac{\partial L}{\partial q} = 0
```

最簡單的例子是彈簧。$`L = \tfrac12 m\dot x^2 - \tfrac12 k x^2`$，代入得 $`m\ddot x = -kx`$，就是牛頓第二定律加虎克定律。這裡的 $`m`$ 和 $`k`$ 是兩個帶單位的係數，方程本身不告訴你它們多大，要拿實驗量。

場的情形一樣，只是把 $`q(t)`$ 換成場 $`\phi(x,t)`$，把 $`L`$ 換成拉格朗日密度 $`\mathcal{L}`$：

```math
\partial_\mu \frac{\partial \mathcal{L}}{\partial(\partial_\mu \phi)} - \frac{\partial \mathcal{L}}{\partial \phi} = 0
```

另一個常用的形式是哈密頓量 $`H = p\dot q - L`$，其中 $`p = \partial L/\partial\dot q`$ 是正則動量。彈簧的 $`H = p^2/2m + kx^2/2`$，就是總能量。量子力學會從 $`H`$ 出發。

### 1B　群論線的共同工具：群、表示、不變量

群論線只需要四個觀念。

1. **群**：一組變換，任兩個接連做還是組裡的一個，每個都能還原。例如三格點環的循環 $`\lbrace 1, P, P^2 \rbrace`$：$`P`$ 把第 1 格送到第 2 格、第 2 格送到第 3 格、第 3 格送回第 1 格，$`P^3 = 1`$。
2. **表示**：把群的每個元素寫成矩陣，讓矩陣乘法照著群的乘法走。$`P`$ 寫成 3×3 的循環置換矩陣就是一個表示。
3. **不可約表示**：不能再拆成更小、各自封閉的部分的表示。它是群論裡的「元素」，就像化學的元素。$`Z_3`$ 的不可約表示是三個一維的，$`P`$ 分別作用成乘上 $`1`$、$`\omega`$、$`\omega^2`$，其中 $`\omega = e^{2\pi i/3}`$。
4. **不變量**：在群的所有變換下不變的式子。拉格朗日量、哈密頓量必須是不變量，因為物理不該因為你換了標記而改變。

決定係數個數的關鍵是舒爾引理（Schur's lemma）的一個推論：

> 一個和群的每個元素都交換的矩陣，在每個不可約表示上只能是一個數；同一種不可約表示出現 $`n`$ 次，就有 $`n\times n`$ 個係數。

所以「和群交換的哈密頓量有幾個自由係數」可以直接數出來，不用知道任何力學。這就是群論線能做、而且只能做的事：數係數、定形狀、定比值。

### 1C　第一個接點：諾特定理

兩條線最早的接點是諾特定理（Noether's theorem）：拉格朗日量在一個連續變換下不變，就有一個守恆量。

| 對稱（群論線） | 守恆量（物理線） |
|:--|:--|
| 時間平移 | 能量 |
| 空間平移 | 動量 |
| 旋轉 SO(3) | 角動量 |
| 波函數的整體相位 U(1) | 電荷（機率） |

群論線只說「這裡有一個守恆量」；守恆量的數值，例如這顆球有多少能量，要物理線和實驗來給。

### 1D　示範：Gell-Mann–Okubo 質量公式

進入三條方程之前，先看一個完整走過三步的例子，因為後面每一章都是同一個套路。

**物理線。** u、d、s 三種夸克如果質量相同，強作用對它們一視同仁，對稱群是味 SU(3)。實際上 $`m_u \approx m_d \ll m_s`$。夸克質量項是 $`\overline{q}\, \mathrm{diag}(m, m, m_s)\, q`$，把對角矩陣拆開：

```math
\mathrm{diag}(m,m,m_s) = \frac{2m+m_s}{3}\,\mathbb{1} + \frac{m-m_s}{\sqrt3}\,\lambda_8,\qquad \lambda_8 = \frac{1}{\sqrt3}\,\mathrm{diag}(1,1,-2)
```

物理告訴我們：破壞對稱的那一項指向 $`\lambda_8`$ 這個方向，大小正比於 $`m - m_s`$。

**群論線。** 哈密頓量 $`H = H_0 + H_8`$，$`H_0`$ 是 SU(3) 不變量，$`H_8`$ 像 $`\lambda_8`$ 那樣變換。群論（Wigner–Eckart 定理）說，在同一個多重態裡，$`H_8`$ 的期望值只能是

```math
M = a + bY + c\left[I(I+1) - \tfrac14 Y^2\right]
```

$`I`$ 是同位旋，$`Y`$ 是超荷。群給的是這個形狀，$`a`$、$`b`$、$`c`$ 三個係數群給不出來。

**接點。** 重子八重態有四個質量（N、Λ、Σ、Ξ），三個係數，剩一條關係【推導】：

```math
2(M_N + M_\Xi) = 3M_\Lambda + M_\Sigma
```

左邊 $`2\times(939+1318) = 4514`$ MeV，右邊 $`3\times1116 + 1193 = 4541`$ MeV，差 0.6%。在十重態裡 $`I = 1 + Y/2`$，方括號那一項變成 $`2 + \tfrac32 Y`$，是 $`Y`$ 的一次式，所以質量變成 $`M = a' + b'Y`$，Δ、Σ\*、Ξ\*、Ω 必須等間距。用前三個（1232、1385、1533 MeV）定出間距約 150 MeV，預言 $`\Omega^-`$ 約 1680 MeV，後來量到 1672 MeV。

分工很清楚：物理線說「s 夸克比較重，破壞沿著 $`\lambda_8`$」；群論線說「沿著 $`\lambda_8`$ 的破壞，在多重態裡只能長成這三項」；實驗定三個係數，剩下的變成預言。

## 第二章　薛丁格方程（能階）

### 2A　物理線：從古典能量到薛丁格方程

**第一步，古典能量。** 質量 $`m`$ 的粒子在位能 $`V`$ 中，總能量

```math
E = \frac{p^2}{2m} + V(x)
```

**第二步，兩個實驗事實。** 光電效應給出普朗克–愛因斯坦關係 $`E = \hbar\omega`$；電子繞射給出德布羅意關係 $`p = \hbar k`$。能量、動量都確定的粒子，對應一個平面波

```math
\psi(x,t) = e^{i(kx-\omega t)}
```

**第三步，把能量關係翻成波的語言。** 對平面波微分：

```math
i\hbar\,\partial_t\psi = \hbar\omega\,\psi = E\,\psi,\qquad -i\hbar\,\partial_x\psi = \hbar k\,\psi = p\,\psi
```

所以「能量」對應算子 $`i\hbar\partial_t`$，「動量」對應 $`-i\hbar\partial_x`$。把古典的能量關係原封不動換成算子，作用在 $`\psi`$ 上，就得到薛丁格方程：

```math
i\hbar\,\frac{\partial\psi}{\partial t} = -\frac{\hbar^2}{2m}\nabla^2\psi + V\psi \equiv \hat H\psi
```

這一步不是證明，是一個大膽的推廣：平面波滿足它是構造出來的，一般的 $`\psi`$ 也滿足，要靠實驗（氫原子光譜）檢驗。

**第四步，檢查它包含牛頓力學。** 把 $`\psi`$ 寫成振幅和相位（Madelung 分解）：

```math
\psi = \sqrt{\rho}\; e^{iS/\hbar}
```

代入薛丁格方程，實部和虛部分開，得到兩條方程：

```math
\partial_t \rho + \nabla\cdot\left(\rho\,\frac{\nabla S}{m}\right) = 0
```

```math
\partial_t S + \frac{|\nabla S|^2}{2m} + V + Q = 0,\qquad Q = -\frac{\hbar^2}{2m}\,\frac{\nabla^2\sqrt\rho}{\sqrt\rho}
```

第一條是機率守恆；第二條是古典力學的 Hamilton–Jacobi 方程，多了一個「量子位能」$`Q`$。令 $`\hbar \to 0`$，$`Q`$ 消失，取速度 $`v = \nabla S/m`$ 就回到 $`m\dot v = -\nabla V`$。所以薛丁格方程不和牛頓對立，牛頓是它在 $`\hbar`$ 很小時的極限。

**第五步，離散化：三格點環。** 把空間換成一排格點，間距 $`a`$，$`\psi_n = \psi(na)`$。二階導數用差分近似：

```math
-\frac{\hbar^2}{2m}\,\psi''(na) \approx -t\,\left(\psi_{n+1} - 2\psi_n + \psi_{n-1}\right),\qquad t = \frac{\hbar^2}{2ma^2}
```

$`t`$ 叫跳躍強度，衡量電子從一格跳到隔壁格的難易。把三個格點排成一圈（第 4 格就是第 1 格），薛丁格方程變成三條耦合的一階 ODE：

```math
i\hbar\,\dot\psi_n = \varepsilon_0\,\psi_n - t\left(e^{i\varphi}\psi_{n+1} + e^{-i\varphi}\psi_{n-1}\right),\qquad n = 1,2,3
```

$`\varepsilon_0`$ 是每格本身的能量（差分留下的 $`2t`$ 加上位能）。相位 $`\varphi`$ 從哪裡來？如果環中間穿過磁通 $`\Phi`$，帶電粒子每跳一步，波函數就多一個相位，繞一圈三步總共 $`3\varphi = q\Phi/\hbar`$（Peierls 相位）。這是磁場在格點上的樣子，第三章會看到它和「局部相位不變」是同一件事。

到這裡，物理線給出一條具體的方程，裡面有三個帶物理意義的量：$`\varepsilon_0`$、$`t`$、$`\varphi`$。

### 2B　群論線：$`Z_3`$ 循環對稱

三個格點排成一圈，轉 120° 看起來一樣。這個對稱就是 $`Z_3`$ = $`\lbrace 1, P, P^2 \rbrace`$：

```math
P = \begin{pmatrix} 0 & 1 & 0\\ 0 & 0 & 1\\ 1 & 0 & 0\end{pmatrix},\qquad (P\psi)_n = \psi_{n+1},\qquad P^3 = \mathbb 1
```

「哈密頓量有這個對稱」的意思是 $`[H, P] = 0`$。群論線接下來只做兩件事。

**第一，數係數。** 三維空間在 $`Z_3`$ 下拆成三個一維不可約表示，每個出現一次。依照舒爾引理，和 $`P`$ 交換的矩陣只能是 $`\mathbb 1`$、$`P`$、$`P^2`$ 的組合；再要求 $`H`$ 厄米（Lean：`HermitianCommutant.hermitian_commute_Pc_iff`，係數唯一由 `hermitian_commute_Pc_iff_existsUnique` 給出）：

```math
H = a\,\mathbb 1 + b\,P + \overline{b}\,P^2,\qquad a\in\mathbb R,\quad b\in\mathbb C
```

共 3 個實係數：$`a`$、$`\mathrm{Re}\,b`$、$`\mathrm{Im}\,b`$。

**第二，定本徵向量。** 不管 $`a`$、$`b`$ 是多少，$`H`$ 的本徵向量永遠是三個傅立葉模式：

```math
v_0 = \tfrac{1}{\sqrt3}(1,1,1),\qquad v_1 = \tfrac{1}{\sqrt3}(1,\omega,\omega^2),\qquad v_2 = \tfrac{1}{\sqrt3}(1,\omega^2,\omega)
```

因為它們正好是 $`P`$ 的本徵向量，本徵值為 $`1`$、$`\omega`$、$`\omega^2`$。代入得能階公式：

```math
E_k = a + b\,\omega^k + \overline{b}\,\omega^{-k} = a + 2|b|\cos\left(\arg b + \frac{2\pi k}{3}\right),\qquad k = 0,1,2
```

再加一個對稱會怎樣？如果還要求鏡射或時間反演對稱，$`b`$ 必須是實數，這時 $`E_1 = E_2`$，兩條能階簡併。化學課的環丙烯基 Hückel 能階就是這種情形。

注意群論線說了什麼、沒說什麼：它說了本徵向量是哪三個、能階公式的形狀；它沒說 $`a`$、$`b`$ 是多少。三個係數對三條能階，**能階本身沒有任何預言**。

### 2C　接點：係數的物理意義，以及立方體的 $`H = i\cdot D`$

把 2A 的方程寫成矩陣，和 2B 對照：

```math
H_{\text{物理}} = \varepsilon_0\,\mathbb 1 - t\,e^{i\varphi}\,P - t\,e^{-i\varphi}\,P^2
```

所以

```math
a = \varepsilon_0,\qquad b = -t\,e^{i\varphi}
```

群論說「形狀是 $`a + bP + \overline{b}P^2`$」，物理說「$`a`$ 是格點能量，$`|b|`$ 是跳躍強度 $`\hbar^2/2ma^2`$，$`\arg b`$ 是磁通相位」。兩條線在這裡對上了：群論留下空格，物理填上意義，實驗填上數字。

**立方體。** repo 的 `CubeInD.lean` 證明 D 就是和 乾 $`=(1,1,1)`$ 做叉積：$`Dv = v \times \text{乾}`$（`D_mulVec_eq_cross_qian`）。`CubeInDSpectrum.lean` 的 `H_spectrum` 證明 $`H = i\cdot D`$ 是厄米矩陣，本徵值 $`0`$、$`\pm\sqrt3`$，本徵向量 $`(1,1,1)`$、$`(1,\omega,\omega^2)`$、$`(1,\omega^2,\omega)`$【推導】。

把 D 寫成 $`P`$ 的組合，$`D = P - P^2`$，所以

```math
i\cdot D = i\,P - i\,P^2 = -\left(e^{-i\pi/2}\,P + e^{i\pi/2}\,P^{\dagger}\right)
```

也就是 $`a = 0`$、$`b = i`$（Lean：`H_eq_hermCirc`）：跳躍強度 $`t = 1`$、每段相位 $`\varphi = -\pi/2`$ 的三格點環。代進能階公式：

```math
E_0 = 2\cos\frac{\pi}{2} = 0,\qquad E_1 = 2\cos\frac{7\pi}{6} = -\sqrt3,\qquad E_2 = 2\cos\frac{11\pi}{6} = \sqrt3
```

和 Lean 證的一樣。零能量的本徵向量 $`(1,1,1)`$ 就是 乾–坤 軸，D 把這條軸壓成零。$`b`$ 是純虛數，表示時間反演被破壞，所以沒有簡併，拆成 $`\pm\sqrt3`$。

$`b`$ 取純虛數、$`a = 0`$，是立方體選定 $`D`$ 的構造，不是 $`Z_3`$ 的要求；$`Z_3`$ 本身仍允許一般的複數 $`b`$。這個構造把 3 個係數壓到只剩 1 個整體尺度 $`\varepsilon`$（$`H = \varepsilon\, i\cdot D`$），結果是【推導】：

```math
E_0 + E_1 + E_2 = 0,\qquad \frac{E_2 - E_0}{E_0 - E_1} = 1\quad\text{（等間距）}
```

兩條式子的份量不同。等間距來自 $`\arg b = \pi/2`$，是可以拿去檢驗的限制。總和為零只反映 $`a = 0`$：$`D`$ 無跡，能量原點選在三條能階的平均；實驗量得到的只有能量差，所以它不算預言。

$`\varepsilon`$ 本身要一個實驗輸入。時間演化是 $`\psi(t) = e^{\varepsilon D t/\hbar}\,\psi(0)`$，也就是繞 乾–坤 軸以角速度 $`\sqrt3\,\varepsilon/\hbar`$ 轉動。

**加一個破壞項。** 仿照 GMO，加上沿 $`\lambda_8`$ 的項，$`H = i\cdot D + \kappa\lambda_8`$：

| $`\kappa`$ | 三條能階 | 間距比 |
|:--|:--|:--|
| 0 | −1.732、0、1.732 | 1.000 |
| 0.5 | −1.810、0.015、1.795 | 0.976 |
| 1 | −2.047、0.096、1.950 | 0.865 |
| 2 | −2.843、0.453、2.390 | 0.588 |

兩個係數（$`\varepsilon`$、$`\kappa`$）對兩個量得到的能量差，沒有剩下可檢驗的關係。$`\sum E = 0`$ 仍然成立，但只因為 $`\lambda_8`$ 和 $`D`$ 都無跡，是能量原點的選擇。等間距的限制被破壞了。這正是 GMO 的算法：加了破壞項之後，看獨立係數能不能把可量的量全部吸收，吸收不完的才是可檢驗的關係。

**這條線目前的限度。** $`0`$、$`\pm\sqrt3`$ 是對稱、等間距的，不像真實的夸克或輕子質量（質量是正的，而且差好幾個數量級）。把同一個循環矩陣當成 $`\sqrt{M}`$ 是文獻上的 Koide 型讀法【假設 K】，但立方體的相位 $`\pi/2`$ 給出 $`m_1/m_3 = 0.010`$，量到的 $`m_e/m_\tau = 0.00029`$，對不上；要用擬合的相位 $`\delta = 0.2223`$【擬合】才對得上，那個 $`\delta`$ 不是群給的。

**從三格點環到 su(3)：第二顆種子 $`B`$。** 把 $`b = x + iy`$ 展開，一般的 $`Z_3`$ 哈密頓量變成

```math
H = a\,\mathbb 1 + x\,(P + P^\dagger) + y\; i(P - P^\dagger) = (a - x)\,\mathbb 1 + x\,J + y\,(i D)
```

其中 $`J`$ 是全為 1 的矩陣，$`P + P^\dagger = J - \mathbb 1`$，$`P - P^\dagger = D`$。扣掉單位矩陣，無跡的方向只有兩個：$`y`$ 乘的是 $`iD`$，就是上面立方體的哈密頓量；$`x`$ 乘的是 $`J - \mathbb 1`$。把這兩個厄米方向各乘上 $`i`$ 變成反厄米，得到 $`i\cdot iD = -D`$ 和 $`i(J - \mathbb 1) = B`$。repo 的 `CubeGeneratesSu3.lean` 正是拿 $`D`$ 和 $`B = i(D^2 + 2\cdot\mathbb 1) = i(J - \mathbb 1)`$ 當兩顆種子（`Bc_eq_I_smul`）。$`D`$ 和 $`B`$ 互相交換（`Dc_mul_Bc_comm`），只靠它們只能張出二維；再用立方體的四個對角翻號矩陣 $`\mathrm{diag}(1,1,1)`$、$`\mathrm{diag}(1,-1,-1)`$、$`\mathrm{diag}(-1,1,-1)`$、$`\mathrm{diag}(-1,-1,1)`$ 去共軛，取實線性組合，再加兩個交換子，就得到整個 su(3)（`cubeLieClosure_eq_su3`）【推導】。所以第三章用到的 su(3)，是從這一章已經出現的兩個矩陣長出來的：$`D`$ 來自 $`P`$ 的反對稱部分，$`B`$ 來自 $`P`$ 的對稱部分。

## 第三章　楊–米爾斯方程（色）

### 3A　物理線：從勞侖茲力到楊–米爾斯

**第一步，勞侖茲力是實驗事實。** 帶電粒子在電磁場中受力 $`m\ddot{\mathbf x} = q(\mathbf E + \mathbf v\times\mathbf B)`$。用位勢寫，$`\mathbf E = -\nabla\phi - \partial_t\mathbf A`$，$`\mathbf B = \nabla\times\mathbf A`$。

**第二步，找出產生它的拉格朗日量。** 試

```math
L = \tfrac12 m\,\mathbf v^2 - q\phi + q\,\mathbf v\cdot\mathbf A
```

代入 Euler–Lagrange，左邊是 $`\dfrac{d}{dt}(m\mathbf v + q\mathbf A)`$，右邊是 $`-q\nabla\phi + q\nabla(\mathbf v\cdot\mathbf A)`$，整理後正好是勞侖茲力。正則動量變成 $`\mathbf p = m\mathbf v + q\mathbf A`$，哈密頓量

```math
H = \frac{(\mathbf p - q\mathbf A)^2}{2m} + q\phi
```

這個「把 $`\mathbf p`$ 換成 $`\mathbf p - q\mathbf A`$」叫最小耦合。它不是假設，是勞侖茲力逼出來的。

**第三步，量子化之後出現相位自由。** 把 $`\mathbf p \to -i\hbar\nabla`$ 代進第二章的薛丁格方程：

```math
i\hbar\,\partial_t\psi = \frac{1}{2m}\left(-i\hbar\nabla - q\mathbf A\right)^2\psi + q\phi\,\psi
```

這條方程有一個特別的性質：同時做

```math
\psi \to e^{iq\chi(x,t)/\hbar}\,\psi,\qquad \mathbf A \to \mathbf A + \nabla\chi,\qquad \phi \to \phi - \partial_t\chi
```

方程完全不變，$`\mathbf E`$、$`\mathbf B`$ 也不變。每一點的相位可以各自轉（局部相位），只要位勢跟著補償。第二章三格點環的 Peierls 相位，就是這件事在格點上的樣子。

**第四步，電磁場自己的方程。** 把 $`\phi`$、$`\mathbf A`$ 合成四維的 $`A_\mu`$，場強 $`F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu`$（它的分量就是 $`\mathbf E`$、$`\mathbf B`$）。在局部相位變換下不變、又最簡單的場拉格朗日量是

```math
\mathcal L = -\tfrac14 F_{\mu\nu}F^{\mu\nu} - j_\mu A^\mu
```

對 $`A_\nu`$ 做 Euler–Lagrange 得 $`\partial_\mu F^{\mu\nu} = j^\nu`$，這是馬克士威方程中的高斯定律和安培–馬克士威定律；另外兩條由 $`F`$ 的定義自動成立。

**第五步，夸克有三種「色」。** 三個實驗事實要求夸克多一個三值的內部自由度：$`\Delta^{++}`$ 由三個同自旋的 u 夸克組成，沒有色就違反包立不相容原理；正負電子對撞產生強子的比率 $`R`$，量到的值要乘 3 才對；$`\pi^0 \to \gamma\gamma`$ 的衰變率也要乘 3。所以夸克的波函數有三個分量，$`\psi = (\psi_r, \psi_g, \psi_b)`$。

**第六步，把局部相位推廣成局部的 3×3 轉動。** 電磁的相位 $`e^{i\alpha(x)}`$ 是一個數。現在每一點可以各自做一個 3×3 么正矩陣 $`U(x)`$。仿照第三步，要讓方程不變，就得引進八個場 $`A^a_\mu`$（$`a = 1,\dots,8`$），協變導數

```math
D_\mu = \partial_\mu - i g\, A^a_\mu T^a
```

$`T^a`$ 是 3×3 的生成元。差別在於矩陣不交換，所以場強多了一個非線性項：

```math
F^a_{\mu\nu} = \partial_\mu A^a_\nu - \partial_\nu A^a_\mu + g\,f^{abc}A^b_\mu A^c_\nu
```

拉格朗日量

```math
\mathcal L_{\text{QCD}} = -\tfrac14 F^a_{\mu\nu}F^{a\,\mu\nu} + \sum_q \overline{\psi}_q\left(i\gamma^\mu D_\mu - m_q\right)\psi_q
```

其中 $`\gamma^\mu`$ 是狄拉克矩陣，$`\overline{\psi} = \psi^\dagger\gamma^0`$，$`f^{abc}`$ 是 SU(3) 的結構常數（3B 再定義），$`q`$ 跑遍六種夸克。

對 $`A^a_\nu`$ 和 $`\overline{\psi}`$ 做 Euler–Lagrange，得到楊–米爾斯方程和狄拉克方程：

```math
\left(D_\mu F^{\mu\nu}\right)^a = \partial_\mu F^{a\,\mu\nu} + g\,f^{abc}A^b_\mu F^{c\,\mu\nu} = -g\,\overline{\psi}\gamma^\nu T^a\psi
```

```math
\left(i\gamma^\mu D_\mu - m_q\right)\psi_q = 0
```

右邊的負號是在 $`D = \partial - igA`$、度規 $`(+,-,-,-)`$ 的約定下得到的【推導，腳本用 sympy 驗過】；換成 $`D = \partial + igA`$，正負號就反過來，物理不變。$`f^{abc}`$ 那一項是馬克士威方程沒有的：膠子自己帶色，會和自己作用，所以方程是非線性 PDE。

**第七步，量子修正讓耦合常數隨能量跑動。** 真空中不斷有虛粒子對生滅。夸克對像電介質一樣遮蔽色荷，膠子卻反過來讓色荷在遠處看起來更強。結果耦合強度 $`\alpha_s = g^2/4\pi`$ 隨量測的能量尺度 $`\mu`$ 改變，滿足一條 ODE：

```math
\frac{d\alpha_s}{d\ln\mu^2} = -\frac{\beta_0}{4\pi}\,\alpha_s^2 - \frac{\beta_1}{16\pi^2}\,\alpha_s^3,\qquad \beta_0 = 11 - \tfrac23\, n_f
```

只留一圈時可以直接解：

```math
\alpha_s(\mu) = \frac{\alpha_s(\mu_0)}{1 + \dfrac{\beta_0\,\alpha_s(\mu_0)}{4\pi}\,\ln\dfrac{\mu^2}{\mu_0^2}}
```

只要夸克味數 $`n_f \le 16`$，$`\beta_0 > 0`$，能量越高耦合越弱，這就是漸近自由。

### 3B　群論線：SU(3) 規範對稱

**群和表示。** 對稱群是 SU(3)：行列式為 1 的 3×3 么正矩陣。夸克在基本表示 **3**，膠子在伴隨表示 **8**（$`8 = 3^2 - 1`$，對應 8 個生成元）。結構常數 $`f^{abc}`$ 由 $`[T^a, T^b] = i f^{abc}T^c`$ 定義，完全是群的資料。

**列出所有不變項。** 要求局部 SU(3) 不變、勞侖茲不變，而且量綱不超過 4（可重整化），能寫的項只有四種：

| 不變項 | 意義 | 係數 |
|:--|:--|:--|
| $`F^a_{\mu\nu}F^{a\,\mu\nu}`$ | 膠子動能 | $`1/g^2`$（重新縮放後的寫法，見下） |
| $`\overline{\psi}_q\, i\gamma^\mu D_\mu\psi_q`$ | 夸克動能與耦合 | 歸一化，沒有新係數 |
| $`\overline{\psi}_q\psi_q`$ | 夸克質量 | 六個 $`m_q`$ |
| $`F^a_{\mu\nu}\tilde F^{a\,\mu\nu}`$ | θ 項（$`\tilde F^{a\,\mu\nu} = \tfrac12\epsilon^{\mu\nu\rho\sigma}F^a_{\rho\sigma}`$ 是對偶場強） | $`\overline{\theta}`$（實驗上小於 $`10^{-10}`$） |

**兩種寫法的換算。** 3A 把 $`g`$ 放在 $`D_\mu`$ 和 $`F^a_{\mu\nu}`$ 裡，動能項前面是 $`-\tfrac14`$。把場重新縮放成 $`A'^a_\mu = g A^a_\mu`$，協變導數變成 $`D_\mu = \partial_\mu - i A'^a_\mu T^a`$，場強 $`F'^a_{\mu\nu} = g F^a_{\mu\nu}`$ 裡不再有 $`g`$，動能項變成 $`-\tfrac{1}{4g^2}F'^a_{\mu\nu}F'^{a\,\mu\nu}`$。上表的係數 $`1/g^2`$ 指的是這個寫法；兩種寫法描述同一個理論。

群論也說了什麼不能寫：膠子質量項 $`A^a_\mu A^{a\,\mu}`$ 不是規範不變量，所以膠子沒有質量。這是群論線的「禁止」，物理線推不出來。

**係數計數。** 完整 QCD 有 8 個係數：$`g`$、六個夸克質量、$`\overline{\theta}`$。純膠子有 $`g`$ 和 $`\theta_{\mathrm{YM}}`$ 兩個；取 $`\theta_{\mathrm{YM}} = 0`$ 時，只剩一個耦合 $`g`$。

**群給出的純數。** 三膠子、四膠子頂點的相對強度由 $`f^{abc}`$ 固定；色因子是 $`C_F = 4/3`$（基本表示的卡西米爾）、$`C_A = 3`$（伴隨表示）、$`T_F = 1/2`$。

### 3C　接點：係數、立方體的 Wilson 作用量、$`\alpha_s`$ 的數值

**$`\beta_0`$ 是兩條線合作的產物。** 一圈的迴圈計算（物理線）給出

```math
\beta_0 = \frac{11}{3}\,C_A - \frac43\,T_F\, n_f
```

$`11/3`$ 和 $`4/3`$ 來自迴圈積分，$`C_A`$、$`T_F`$ 來自群。代入 $`C_A = 3`$、$`T_F = 1/2`$ 才得到 $`11 - \tfrac23 n_f`$。repo 的 `CG/ColourFactors` 證了 $`C_F`$、$`C_A`$、$`T_F`$ 與 $`3\beta_0 = 33 - 2n_f`$【推導，色因子在 Lean；11/3、4/3 是輸入】。換成別的群，迴圈積分一樣，$`C_A`$ 不同，跑動就不同。這是一個分工很乾淨的例子。

**立方體給出 Wilson 規範作用量的有限格點範例。** 把時空換成格點，每條邊放一個 SU(3) 矩陣 $`U`$，每個小方格（面）四條邊乘起來是 $`U_P`$。格點作用量是

```math
S = \frac{2}{g_0^2}\sum_{\text{面}}\left(3 - \mathrm{Re}\,\mathrm{tr}\,U_P\right) = \beta\sum_{\text{面}}\left(1 - \tfrac13\,\mathrm{Re}\,\mathrm{tr}\,U_P\right),\qquad \beta = \frac{6}{g_0^2}
```

$`g_0`$ 是格點的裸耦合。repo 在單一立方體上證了三件事【推導】：立方體的共軛生成 su(3)（`cubeLieClosure_eq_su3`）；每個面的 $`3 - \mathrm{Re}\,\mathrm{tr}\,U_P`$ 和整個作用量都是規範不變的（`plaqEnergy_gaugeAct`、`wilsonAction_gaugeAct`）；在反向邊放逆矩陣的條件下（`ReverseInv`），24 個角點項的總和是 6 個面各算一次的 4 倍（`wilsonAction_eq_four_mul_faces`）。這是一個立方體上的有限範例，是 3B 表格第一列「$`F^2`$ 是不變項」在格點上的樣子。真正的格點 QCD 是在四維格點上用同一個標準 Wilson 作用量，那一步不在 Lean 裡。

小格距展開【推導】：令 $`U_P = e^{\epsilon X}`$，$`X`$ 反厄米、無跡，則

```math
3 - \mathrm{Re}\,\mathrm{tr}\,U_P = -\frac{\epsilon^2}{2}\,\mathrm{tr}\,X^2 + O(\epsilon^4)
```

腳本用隨機的 $`X`$ 驗證，$`\epsilon = 0.01`$ 時兩邊比值是 0.99988。在四維格點上，對平滑的規範場，面迴路在最低階是 $`U_P = \exp(\pm i a^2 g_0 F_{\mu\nu})`$，其中 $`a`$ 是格距， $`F_{\mu\nu} = F^a_{\mu\nu}T^a`$ 是 3A 的厄米場強，正負號看迴路方向；也就是 $`\epsilon X = \pm i a^2 g_0 F_{\mu\nu}`$。代回去，作用量的連續極限（歐氏時空）是 $`\tfrac14\int F^a_{\mu\nu}F^a_{\mu\nu}`$，就是 3A 第六步的楊–米爾斯純規範項。物理線從勞侖茲力一路推到的式子，和群論線從立方體出發構造的式子，在這裡對上，唯一的自由係數是 $`\beta = 6/g_0^2`$。下面代入跑動方程的 $`\alpha_s`$ 則是指定重整化方案（通常是 $`\overline{\mathrm{MS}}`$）下的值，和 $`g_0`$ 要經過匹配才能互換。

**第一個具體數字。** 給 Z 玻色子質量處的 $`\alpha_s(M_Z) = 0.1180`$【輸入】，解跑動 ODE（在 $`m_b = 4.18`$ GeV 換 $`n_f`$；兩圈係數 $`\beta_1 = 102 - \tfrac{38}{3}n_f`$ 當外加輸入）：

| | $`\alpha_s(m_b)`$ | $`\alpha_s(m_\tau)`$ | $`\alpha_s(m_c)`$ |
|:--|:--|:--|:--|
| 一圈 | 0.212 | 0.279 | 0.319 |
| 兩圈 | 0.224 | 0.313 | 0.374 |

τ 衰變萃取的 $`\alpha_s(m_\tau)`$ 大約在 0.31 到 0.33 之間（正式對照請查最新 PDG），兩圈值落在裡面。

**維度嬗變。** 取 $`\theta_{\mathrm{YM}} = 0`$ 時，純膠子理論只有一個係數 $`g`$，而 $`g`$ 會跑動，所以它等價於一個能量尺度 $`\Lambda`$（一圈估計 $`\Lambda^{(5)} \approx 88`$ MeV，只作示意）。結論是：在這個前提下，純膠子世界裡所有無單位的比值，例如膠球質量比，都被群和方程鎖死，帶單位的數只要一個尺度。真的要算出質子質量，需要大規模格點計算，這個環境做不到。

## 第四章　味：質量矩陣、對角化與跑動

### 4A　物理線：質量從哪裡來，混合從哪裡來

**第一步，質量在場方程裡的樣子。** 相對論的能量關係 $`E^2 = p^2c^2 + m^2c^4`$，照第二章的做法換成算子（自然單位 $`\hbar = c = 1`$），得到 Klein–Gordon 方程：

```math
\left(\partial_t^2 - \nabla^2 + m^2\right)\phi = 0
```

它來自拉格朗日量 $`\mathcal L = \tfrac12(\partial_\mu\phi)(\partial^\mu\phi) - \tfrac12 m^2\phi^2`$。質量就是拉格朗日量裡「場的平方」那一項的係數。電子這類自旋 1/2 的粒子滿足狄拉克方程 $`(i\gamma^\mu\partial_\mu - m)\psi = 0`$，質量項是

```math
-m\,\overline{\psi}\psi = -m\left(\overline{\psi}_L\psi_R + \overline{\psi}_R\psi_L\right)
```

它把左手和右手分量接在一起。

**第二步，三代粒子讓質量變成矩陣。** 電子、緲子、陶子是性質相同的三代。最一般的質量項是

```math
-\overline{\psi}_{L\,i}\,M_{ij}\,\psi_{R\,j},\qquad i,j = 1,2,3
```

$`M`$ 是 3×3 複矩陣。在標準模型裡它來自和希格斯場的湯川耦合 $`y_{ij}`$，希格斯取真空期望值 $`v`$ 之後，$`M = y\,v/\sqrt2`$。

**第三步，有確定質量的粒子是 $`M`$ 的「本徵態」。** 做奇異值分解

```math
M = U_L\,\mathrm{diag}(m_1,m_2,m_3)\,U_R^\dagger
```

$`U_L`$ 的各直行就是有確定質量的那些組合，$`m_k`$ 是實驗量到的質量。

**第四步，混合矩陣。** 弱作用把 $`\nu_e`$ 和電子配對、$`\nu_\mu`$ 和緲子配對。帶電輕子的質量矩陣用 $`U_l`$ 對角化、微中子的用 $`U_\nu`$，兩組基底不一致，差異就是

```math
U_{\text{PMNS}} = U_l^\dagger\,U_\nu
```

標準參數化用三個角 $`\theta_{12}`$、$`\theta_{13}`$、$`\theta_{23}`$ 和一個相位 $`\delta`$。其中第一直行（對應質量本徵態 $`\nu_1`$）的大小是

```math
|U_{e1}|^2 = c_{12}^2\,c_{13}^2,\qquad |U_{\mu1}|^2 = \left|s_{12}c_{23} + c_{12}s_{23}s_{13}e^{i\delta}\right|^2
```

這裡 $`c_{ij} = \cos\theta_{ij}`$，$`s_{ij} = \sin\theta_{ij}`$。

**第五步，微中子振盪就是第二章的薛丁格方程。** 能量 $`E`$ 的微中子，質量本徵態 $`k`$ 的相位以 $`m_k^2/2E`$ 的速率轉動。在味基底裡，時間演化是

```math
i\,\frac{d\nu_\alpha}{dt} = \sum_\beta\left(\frac{U\,\mathrm{diag}(m_1^2,m_2^2,m_3^2)\,U^\dagger}{2E}\right)_{\alpha\beta}\nu_\beta
```

只看兩代時，振盪機率是

```math
P(\nu_\alpha\to\nu_\beta) = \sin^2 2\theta\;\sin^2\frac{\Delta m^2 L}{4E}
```

所以實驗量得到的是混合角和質量平方差 $`\Delta m^2`$，不是質量本身。

**第六步，係數隨能量跑動。** 微中子的質量來自一個有效係數矩陣 $`\kappa`$（Weinberg 算符的係數），它在高能尺度由某個理論給定，再跑到低能。一圈的 RG 方程（Antusch 等人 2003）是

```math
16\pi^2\,\frac{d\kappa}{d\ln\mu} = C\left[(Y_e^\dagger Y_e)^T\kappa + \kappa\,(Y_e^\dagger Y_e)\right] + \alpha_\kappa\,\kappa,\qquad C = -\tfrac32
```

$`Y_e`$ 是帶電輕子的湯川矩陣；$`\alpha_\kappa`$ 含規範耦合和頂夸克湯川，對三代一視同仁。

### 4B　群論線：$`A_4`$、$`S_4`$ 與殘餘對稱

**群。** 立方體的 $`P`$（三軸循環）和 $`X = \mathrm{diag}(1,-1,-1)`$ 生成 12 個元素的群，`CubeS4.lean` 證明 $`\langle P, X\rangle \cong A_4`$；再加上 $`T`$，$`\langle P,X,T\rangle \cong S_4`$（作用在四條體對角線上）【推導，Lean：`CubeS4.iso_summary`】。

**表示。** $`A_4`$ 有四個不可約表示：$`\mathbf 1`$、$`\mathbf 1'`$、$`\mathbf 1''`$、$`\mathbf 3`$。三代輕子放進三重態 **3**。

**張量積分解。** 兩個三重態 $`\mathbf a = (a_1,a_2,a_3)`$、$`\mathbf b = (b_1,b_2,b_3)`$ 相乘【推導，numpy 驗過；Lean：`FlavourA4.tensor_decomposition`】：

```math
\mathbf 3\otimes\mathbf 3 = \mathbf 1\oplus\mathbf 1'\oplus\mathbf 1''\oplus\mathbf 3_s\oplus\mathbf 3_a
```

```math
\mathbf 1:\ a_1b_1 + a_2b_2 + a_3b_3
```

```math
\mathbf 1',\ \mathbf 1'':\ a_1b_1 + \omega^{2}a_2b_2 + \omega\, a_3b_3,\qquad a_1b_1 + \omega\, a_2b_2 + \omega^2 a_3b_3
```

（兩式互為共軛；哪一個叫 $`\mathbf 1'`$ 依約定。）

```math
\mathbf 3_s:\ (a_2b_3 + a_3b_2,\ a_3b_1 + a_1b_3,\ a_1b_2 + a_2b_1),\qquad \mathbf 3_a:\ \mathbf a\times\mathbf b
```

質量項必須是單態，所以這張表就是「允許的質量項清單」。

**殘餘對稱。** 引進旗子場（flavon）$`\varphi`$，它取一個指向，對稱就被打破成保留那個指向的子群：

- 帶電輕子：$`\langle\varphi\rangle \propto (1,1,1)`$，也就是 乾 的方向，$`A_4`$ 被打破成 $`Z_3`$ = $`\langle P\rangle`$。
- 微中子：另外假設質量項保留 $`Z_2`$ = $`\langle XT\rangle`$【假設】。

$`\langle XT\rangle`$ 不在 $`A_4`$ 裡。$`A_4`$ = $`\langle P, X\rangle`$ 的每個矩陣行列式都是 $`+1`$；$`T`$ 交換後兩個座標，行列式 $`-1`$，所以 $`\det(XT) = -1`$。$`XT`$ 屬於較大的立方體群 $`S_4 = \langle P, X, T\rangle`$。因此微中子這一步不是「$`A_4`$ 破缺後留下的子群」，而是對微中子質量項另加的對稱要求。

**群論線能說的兩件事。** 第一，保留 $`\langle P\rangle`$ 的 $`M_lM_l^\dagger`$ 和 $`P`$ 交換，所以它的本徵向量就是第二章那三個傅立葉模式。第二，保留 $`\langle XT\rangle`$ 的對稱質量矩陣必有本徵向量 $`(0,1,1)/\sqrt2`$，因為那是 $`XT`$ 本徵值為 $`-1`$ 的唯一方向（Lean：`FlavourA4.XT_invariant_eigen`、`XT_odd_iff`）。

**為什麼這裡會出純數字。** 對角化只看矩陣的形狀，不看大小：把 $`M`$ 換成 $`\lambda M`$，本徵向量不變。所以混合角是無單位的純數，可以不靠任何能量尺度由群算出來。這是味這條線和色、能階兩條線最大的不同。

### 4C　接點：混合角、質量、跑動

**帶電輕子的混合就是 $`H = i\cdot D`$ 的本徵基底。** 質量項 $`y_e(L\varphi)_{\mathbf 1}e^c + y_\mu(L\varphi)_{\mathbf 1''}\mu^c + y_\tau(L\varphi)_{\mathbf 1'}\tau^c`$（$`L`$ 是三代輕子組成的三重態，$`e^c`$、$`\mu^c`$、$`\tau^c`$ 是右手帶電輕子，各屬一種單態），取 $`\langle\varphi\rangle = v_\varphi(1,1,1)`$，給出【推導】

```math
M_l = \sqrt3\,v_\varphi\;U_\omega\;\mathrm{diag}(y_e,y_\mu,y_\tau),\qquad U_\omega = \frac{1}{\sqrt3}\begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix}
```

$`U_\omega`$ 的三個直行正是第二章 $`H = i\cdot D`$ 的三個本徵向量。三個湯川係數對三個質量，質量本身沒有預言【擬合】；但左手混合被群固定為 $`U_\omega`$。

而且 $`\mathbf 3_a`$ 收縮配上 $`\langle\varphi\rangle\propto(1,1,1)`$，就是 D 本身：

```math
(\mathbf a\otimes\varphi)_{\mathbf 3_a} = \mathbf a\times\text{乾} = D\,\mathbf a
```

（Lean 的 `D_mulVec_eq_cross_qian`。）所以 D 在味的語言裡，是「三重態和指向 乾 的旗子場做反對稱收縮」。能階線和味線在這裡用的是同一個物件。

**TM1：只用 $`\theta_{13}`$ 當輸入。** 兩個殘餘對稱合起來，再把 $`XT`$ 的一維奇本徵空間（本徵值 $`-1`$）指定為 $`\nu_1`$【假設，TM1 的選擇】，$`U_{\text{PMNS}}`$ 的第一直行是【推導】

```math
U_\omega^\dagger\,\frac{(0,1,1)^T}{\sqrt2} = \frac{(2,-1,-1)^T}{\sqrt6}\quad\Longrightarrow\quad \left(|U_{e1}|^2,\ |U_{\mu1}|^2,\ |U_{\tau1}|^2\right) = \left(\tfrac23,\ \tfrac16,\ \tfrac16\right)
```

腳本用 200 個隨機的 $`XT`$ 不變矩陣驗過；Lean 的 `FlavourA4.tm1_first_column` 對每個滿足 $`XT\,u = -u`$ 的單位向量 $`u`$ 證了平方模長 $`(2/3, 1/6, 1/6)`$。哪個質量態是 $`\nu_1`$、帶電輕子混合是 $`U_\omega`$，在 Lean 裡仍是輸入。和 4A 第四步的參數化對照，$`c_{12}^2c_{13}^2 = 2/3`$，所以

```math
\sin^2\theta_{12} = 1 - \frac{2}{3\cos^2\theta_{13}}
```

這條關係式 (R1) 是 Lean 定理 `FlavourA4.tm1_sin_sq_theta12`；下表代入量到的 $`\theta_{13}`$ 得到的數值，是外部輸入之後的計算。

| $`\sin^2\theta_{12}`$ | 對應的 $`\sin^2\theta_{13}`$ |
|:--|:--|
| 0.3184（P1 中心） | 0.02191 |
| 0.3171、0.3196（P1 帶寬兩端） | 0.02377、0.02018 |

$`|U_{\mu1}|^2 = 1/6`$ 則給出 $`\theta_{23}`$ 和 $`\delta`$ 的關係（取 $`\sin^2\theta_{13} = 0.0219`$）：

| $`\sin^2\theta_{23}`$ | $`\delta`$ |
|:--|:--|
| 0.45 | ±102.8° |
| 0.50 | ±90.0° |
| 0.55 | ±77.2° |

這兩張表和 `notes/preregistration/PREREGISTRATION_TM1.md` 預先登記的 P1、P2 一致，而且完全沒用到任何能量尺度。這就是這條預言能等 JUNO 判決的原因。要注意的是，給定 $`\theta_{13}`$ 之後，第一條關係固定 $`\theta_{12}`$，第二條只把 $`\theta_{23}`$ 和 $`\delta`$ 綁在一條曲線上，沿曲線還能移動，所以混合角部分還剩 1 個連續自由度（Majorana 相位另計）。

判讀時要注意兩件事。第一，用登記檔的主判準 F2：已發表的 $`(\sin^2\theta_{23}, \delta)`$ 二維 $`3\sigma`$ 允許區域，是否和 TM1 曲線帶（含 $`\theta_{13}`$ 的 $`3\sigma`$ 寬度）完全不相交。原登記檔另列的「F2 特例」不能整段沿用：依同一組公式，$`\sin^2\theta_{23} = 0.30`$ 或 $`0.70`$ 時 TM1 只要求 $`|\sin\delta| \approx 0.28`$，`notes/preregistration/ERRATUM_TM1_F2.md` 已經更正這一點。第二，P1 的 0.3184 是採用 TM1、再代入量到的 $`\theta_{13}`$（主要來自反應爐實驗）的結果；登記檔已經揭露，TM1 是看過資料後從 TM1、TM2 兩個候選中選出來的，所以 P1 只能算半個預言，沒有對資料做過調整的是 P2 的曲線。

**質量要靠選定質量項。** 一般 $`XT`$ 不變的對稱複矩陣有 7 個實參數，對 3 個質量、$`\theta_{13}`$、$`\theta_{23}`$ 或 $`\delta`$、兩個 Majorana 相位，共 7 個量：質量完全沒有預言。要有預言就得選定具體的質量項，例如一個最小選法【假設 H-TM1min】：

```math
M_\nu = a\,\mathbb 1 + b\,E_{23} + c\,N,\qquad E_{23} = \begin{pmatrix}0&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad N = \begin{pmatrix}0&1&-1\\1&0&0\\-1&0&0\end{pmatrix}
```

共 5 個實參數（$`a`$ 是實數，$`b`$、$`c`$ 是複數），擬合到四個輸入【輸入】：$`\Delta m^2_{21} = 7.49\times10^{-5}\ \mathrm{eV}^2`$、$`\Delta m^2_{31} = 2.513\times10^{-3}\ \mathrm{eV}^2`$、$`\sin^2\theta_{13} = 0.0220`$，以及 $`\sin^2\theta_{23}`$ 分別取 0.45、0.50、0.56，正常排序。四個輸入都要求精確符合這些中心值（殘差小於 $`10^{-6}`$），沒有放入實驗誤差；另外要求 TM1 那一行 $`|U_{e1}|^2 = 2/3`$ 屬於 $`\nu_1`$。5 個參數配 4 條方程，解集合是一條曲線，所以質量沒有單一值，只有下限。

**下限怎麼求。** 從 1500 個隨機起點做最小平方擬合，收集所有精確解，取其中最小的 $`m_1`$；$`\Delta m^2`$ 固定時 $`\sum m`$ 隨 $`m_1`$ 單調增加，所以 $`\sum m`$ 的下限出現在同一點。另一支獨立寫的程式（不同亂數、Levenberg–Marquardt 求解，再加上「固定 $`m_1`$，用二分法找最小的可行值」）重算的結果相同：

| $`\sin^2\theta_{23}`$ | $`m_1`$ 下限 | $`\sum m`$ 下限 |
|:--|:--|:--|
| 0.45 | 13.5 meV | 81.5 meV |
| 0.50 | 13.2 meV | 80.8 meV |
| 0.56 | 13.7 meV | 81.8 meV |

所以在這三個 $`\theta_{23}`$ 值上，$`m_1 \ge 13`$ meV、$`\sum m`$ 約 81 meV 以上（0.50 時是 80.8 meV）。這是數值搜尋得到的下限：隨機起點找不到更小的解，但沒有解析證明；而且只用了中心值，輸入的實驗誤差會讓下限移動，這裡沒有算。這是筆記另外加的模型，不是登記檔的預言。

**跑動會不會改掉 0.3184？** 看 4A 第六步的 RG 方程。$`\alpha_\kappa\,\kappa`$ 那一項正比於 $`\kappa`$ 本身，只改變整體大小，不改變本徵向量，所以不動混合角，這又是「對角化只看形狀」。只有 $`C(Y_e^\dagger Y_e)`$ 那一項對三代不一樣，它由 $`y_\tau^2/16\pi^2`$ 主導，很小。`notes/rg_p1_running.py` 和 `notes/rg_p1_degenerate.py` 把規範耦合、湯川矩陣和 $`\kappa`$ 一起跑（一圈）：在 $`2\times10^{16}`$ GeV 放嚴格的 TM1，跑到 $`M_Z`$，把低能的 $`\Delta m^2`$、$`\sin^2\theta_{13} = 0.02191`$、$`\theta_{23}`$ 擬合到實驗值，再讀出 $`\Delta = \sin^2\theta_{12}(M_Z) - 0.3184`$。標準模型、正常排序、Majorana 相位取最壞的 $`\alpha_{21} = 0`$【結果，一圈】：

| 最輕質量 $`m_1`$ | $`\sum m`$ | $`\Delta`$ | 是 JUNO 誤差的幾倍 |
|:--|:--|:--|:--|
| 0 | 59 meV | $`-7.5\times10^{-6}`$ | 0.005 |
| 20 meV | 96 meV | $`-1.6\times10^{-4}`$ | 0.10 |
| 50 meV | 172 meV | $`-9.5\times10^{-4}`$ | 0.59 |
| 100 meV | 312 meV | $`-3.8\times10^{-3}`$ | 2.3 |
| 200 meV | 606 meV | $`-1.5\times10^{-2}`$ | 9.3 |
| 300 meV | 904 meV | $`-3.3\times10^{-2}`$ | 21 |

JUNO 的目標誤差約 0.0016。修正嚴格照 $`|m_1 + m_2 e^{i\alpha_{21}}|^2/\Delta m^2_{21}`$ 放大（20 meV 到 0.3 eV 之間比例係數只變 1.4%，所以準簡併時領頭對數式仍然成立，只是倍數大），在 $`m_1 \approx 65`$ meV（$`\sum m \approx 213`$ meV）時等於誤差。宇宙學給 $`\sum m < 0.12`$ eV（Planck 2018；DESI DR2 加 CMB 在 ΛCDM 下更緊，約 0.064 eV），在這個範圍裡正常排序的修正最多約誤差的五分之一，所以 JUNO 的結果可以直接和 0.3184 比。準簡併質量只剩實驗室上限（KATRIN，0.45 eV）允許；那時修正會超過誤差，除非 $`\alpha_{21}`$ 靠近 180°（$`m_1 = 0.2`$ eV 時要在 160° 到 235° 之間）。上表的負號來自主導項，它讓 $`\sin^2\theta_{12}`$ 下降；主導項接近抵消時，次要項可使總修正小幅上升（相位掃描裡 $`m_1 = 0.3`$ eV 時最多 $`+9.7\times10^{-4}`$）。H-TM1min 自己定下相位，在它的質量下限附近 $`\alpha_{21} \approx 180^\circ`$，修正幾乎是 0。反排序即使最輕質量為 0，修正也有誤差的六成；在 MSSM 裡主導項讓修正往上，而且大得多（$`\tan\beta = 10`$ 時 $`m_1 \approx 8`$ meV 就超過誤差）。反排序、MSSM、相位窗口、H-TM1min 和誤差預算（標準模型約 ±10%，主要來自 TM1 成立的尺度）的完整表在 `notes/RG_P1.md`。只算到一圈，也沒有放重的右手微中子。

## 第五章　總結

### 5.1　總表

| | 物理線的方程 | 群論線的形狀 | 自由係數 | 剩下的預言 |
|:--|:--|:--|:--|:--|
| GMO | 夸克質量項沿 $`\lambda_8`$ | $`a`$、$`bY`$、$`c[\dots]`$ 三項（見 1D） | 3（八重態） | 八重態一條質量關係；十重態等間距 |
| 能階，一般 $`Z_3`$ | 三格點環 $`i\hbar\dot\psi = H\psi`$ | $`a + bP + \overline{b}P^2`$ | 3 | 只有本徵向量 |
| 能階，立方體 | 同上，$`a=0`$、$`b=i`$ | $`\varepsilon\, i\cdot D`$ | 1 | 等間距（$`\sum E = 0`$ 只是能量原點） |
| 色，純膠子 | 楊–米爾斯方程 | $`F^aF^a`$ | 1（取 $`\theta_{\mathrm{YM}} = 0`$；$`g`$ 或 $`\Lambda`$） | 其他能量的 $`\alpha_s`$；所有無單位比 |
| 色，含夸克 | 楊–米爾斯加狄拉克 | 四種不變項 | 8 | 強子譜（要格點計算） |
| 味，帶電輕子 | 質量矩陣對角化 | 保留 $`\langle P\rangle`$ | 3 | 左手混合就是 $`U_\omega`$ |
| 味，TM1 角度 | 混合矩陣 | 再保留 $`\langle XT\rangle`$（在 $`S_4`$ 裡），指定 $`\nu_1`$ | 給定 $`\theta_{13}`$ 後剩 1 個連續自由度 | $`\sin^2\theta_{12}`$ 為 0.3184；$`\theta_{23}`$ 與 $`\delta`$ 的曲線 |
| 味，H-TM1min | 加選定的質量項 | 三項 | 5 | $`\sum m`$ 約 81 meV 以上（假設下，數值搜尋，輸入取中心值） |

### 5.2　學生最常落空的三個地方

1. **以為群論會給出數字。** 群論只給形狀和比值。帶單位的數，至少要一個實驗輸入當尺度。能給純數字的地方，是那些本身就無單位的量：比值、混合角、簡併度。
2. **以為物理推導和對稱無關。** 物理線推出的方程，每一項其實都通過了對稱的檢查。最小耦合 $`\mathbf p \to \mathbf p - q\mathbf A`$ 是勞侖茲力逼出來的，同時也正是局部相位不變所要求的。兩條線在這裡是同一件事的兩種說法。
3. **不數係數。** 先指定模型的自由度、對稱和近似階數，再用群論找出允許的項。係數可以由量測、擬合或理論匹配給定。模型對觀測量留下的限制，例如等間距或混合角關係，就是可以拿去檢驗的內容。粗略地數，觀測量比獨立係數多幾個，就有幾條限制；但係數之間、觀測量之間都可能不獨立，最後要看實際留下了哪些關係。一條也沒有，這個模型就什麼也沒預言。

### 5.3　推導、假設、擬合分清楚

- **推導（群加方程）**：GMO 關係；$`Z_3`$ 只定本徵向量；$`i\cdot D`$ 是帶相位的三格點環，本徵值 $`0`$、$`\pm\sqrt3`$；$`B = i(J - \mathbb 1)`$ 來自同一個 $`P`$ 的對稱部分，$`D`$、$`B`$ 加上四個翻號共軛生成 su(3)；單一立方體上 Wilson 作用量的規範不變（Lean）；四維格點上的小格距展開，$`\beta = 6/g_0^2`$（手算與腳本）；楊–米爾斯方程與色流正負號（在約定下）；$`\beta_0`$ 的色因子；$`\mathbf 3_a`$ 收縮等於 $`D`$；帶電輕子混合等於 $`U_\omega`$；$`XT`$ 不變推出 TM1 第一直行；$`\sin^2\theta_{12}`$ 公式與 $`\theta_{23}`$、$`\delta`$ 的關係式。
- **假設**：這些立方體物件就是物理的色與味（repo 的字典層）；殘餘對稱選 $`\langle P\rangle`$ 和 $`\langle XT\rangle`$（$`XT`$ 在 $`S_4`$ 裡、不在 $`A_4`$ 裡）；把 $`XT`$ 的奇本徵方向指定為 $`\nu_1`$；旗子場的指向；純膠子取 $`\theta_{\mathrm{YM}} = 0`$；Koide 型 $`\sqrt M`$；H-TM1min 的質量項；$`\beta_1`$ 與跑動公式取自標準文獻；迴圈積分的 $`11/3`$、$`4/3`$。
- **擬合與輸入**：$`\alpha_s(M_Z)`$（指定重整化方案）、夸克與輕子質量、$`\Delta m^2`$、$`\theta_{13}`$、$`\theta_{23}`$、Koide 相位 $`\delta`$。

### 5.4　接下來可以推的

1. ~~把「和 $`P`$ 交換的厄米矩陣是 $`a\,\mathbb 1 + bP + \overline{b}P^2`$」寫進 Lean~~：已完成，見 `CubeToSU3/HermitianCommutant.lean`。
2. ~~把 $`\mathbf 3\otimes\mathbf 3`$ 分解和「$`XT`$ 不變推出第一直行 $`= (2/3,1/6,1/6)`$」寫進 Lean~~：已完成，見 `CubeToSU3/FlavourA4.lean`（$`\nu_1`$ 的選擇與 $`U_\omega`$ 仍是輸入）。
3. ~~寫湯川矩陣與 $`\kappa`$ 的 RG 腳本，正式算準簡併情形下 P1 的跑動修正~~：已完成，見 `notes/RG_P1.md`（一圈；兩圈與右手微中子門檻沒有算）。

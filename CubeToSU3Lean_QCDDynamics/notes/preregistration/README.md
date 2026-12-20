# 預先登記檔

這個資料夾放兩份預先登記檔和 v2 附的腳本，內容原樣保留，沒有改動。它們在 2026-09-28 與 2026-10-18 寫定（檔內寫的是容器時鐘，不構成獨立證明）。這次 commit 是它們第一次公開，公開時間以 GitHub 上這個 commit 的時間為準。

| 檔案 | 內容 |
|---|---|
| `PREREGISTRATION_TM1.md` | v1：TM1 的 P1（sin²θ₁₂ = 0.3184）、P2（θ₂₃–δ 曲線）與判準 F1、F2 |
| `PREREGISTRATION_TM1_v2.md` | v2：P3（sin²θ₂₃ = 1/2、δ = 90° 或 270°）與判準 F3a、F3b |
| `wuxing_cp_sign.py` | v2 的腳本，SHA-256 和 v2 檔內登記的值相同 |
| `ERRATUM_TM1_F2.md` | 勘誤：v1 的 F2 特例只在 sin²θ₂₃ 約 0.40–0.60 內成立；判讀改用二維曲線帶的主判準 F2。原檔不改 |

SHA-256：

```
38375486a09a00d1ab1fbb3bf5eb44aeee6802a2b1a3f6efccade141d3b67aba  PREREGISTRATION_TM1.md
492429ad98e647c6ff9662c10a2c2d3f1676ebc0bb6ee4faedb26364903b9ffb  PREREGISTRATION_TM1_v2.md
c02edf309c5ecbbad450a6450214b2c75c6d9bb33ce44a18ac10a262ac0d3bba  wuxing_cp_sign.py
```

v1 提到的 `tm1_curve.py`、`tm1_curve.csv`、`tm1_curve.png` 和 `MANIFEST.sha256` 沒有找到，所以沒有一起放上來。v1 的 P2 重點數值已寫在 v1 檔的 §3 表格裡。

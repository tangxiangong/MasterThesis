# 二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法

本仓库为硕士学位论文 **《二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法》**（*Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation*）的完整项目归档，包含论文与答辩幻灯片源码、第 6 章数值实验的 Julia（Gridap）复现代码，以及后续由 **GPT-6.2 Astra** 完成的针对第 5 章 Crank–Nicolson–SAV–FEM 格式的光滑初值勘误（`correction/`）与非光滑初值完整分析、Lean 4 形式化验证及数值实验（`nonsmooth/`）。

## 研究概述

1. **原始学位论文（`thesis/`）**
   - 讨论二维粘性不可压流体中布朗粒子对应的 Navier–Stokes–Fokker–Planck 耦合方程组。
   - 针对非光滑初值（$H^1$ 初值）带来的 $t \to 0$ 弱奇异性，采用局部加密时间网格、离散 Gronwall 不等式与离散 Ladyzhenskaya 不等式，建立了一阶变步长 Euler–SAV–FEM 格式的无条件能量稳定性与最优误差估计，并通过数值实验加以验证。
   - 第 5 章将 SAV 方法推广至光滑初值下 Navier–Stokes 方程的二阶线性外插 Crank–Nicolson–SAV–FEM 格式；第 7 章展望了结合低正则性指数积分子的 SAV 格式、布朗非高斯聚合物扩散模型与两相流体模型。
2. **第 5 章光滑初值勘误（`correction/`，由 GPT-6.2 Astra 完成）**
   - 保留原两步 Euler–SAV 启动与变步长 CN–SAV 格式，修正了原第 5 章中的相容误差符号、中点标量系数缺陷及非线性闭合漏洞。
   - 在显式半离散正则性假设与充分条件 $\tau^2 \le c_* h$（精确无散元）或 $\tau^2 \le c_* h^{3/2}$（弱无散反对称元）下，给出了完整的二阶时间误差与强稳定性证明（$\alpha \in (1/2, 1)$）。
3. **第 5 章非光滑初值扩展与形式化验证（`nonsmooth/`，由 GPT-6.2 Astra 完成）**
   - 将分级网格 CN–SAV–FEM 分析推广至 $H^1 \cap L^\infty$ 非光滑初值，给出无条件联合能量稳定、充分条件下的 $O(\tau^2 + h^2 \sigma(t_n)^{-1/2})$ 总速度误差与强稳定性证明。
   - 配套 **Lean 4.24.0 + Mathlib** 形式化证明工程（涵盖 1003 条声明、771 条定理，已通过公理依赖审计与 GitHub Actions CI）以及 **Julia / Gridap**（Taylor–Hood 与 Scott–Vogelius 有限元）数值验证包。

## 目录结构

```text
MasterThesis/
├── thesis/                         # 硕士学位论文 LaTeX 源码与 PDF
│   ├── thesis.tex                  # 论文主文件（基于 LZUThesis.cls）
│   ├── thesis.pdf                  # 编译后的论文 PDF
│   ├── LZUThesis.cls               # 兰州大学学位论文模板
│   ├── database.bib                # 参考文献数据库
│   ├── 摘要.txt                    # 中英文摘要纯文本
│   ├── f*.eps                      # 论文数值实验插图
│   └── figures/                    # 校徽与签名等静态资源
├── PPT/                            # 硕士学位论文答辩幻灯片
│   ├── slides.tex                  # Beamer 幻灯片源码（ctexbeamer + lzu.sty）
│   ├── slides.pdf                  # 编译后的答辩 PDF
│   ├── lzu.sty                     # 兰州大学 Beamer 主题样式
│   └── source/                     # 幻灯片背景与校徽素材
├── simulation/                     # 论文第 6 章 Euler–SAV–FEM 数值实验复现（Julia / Gridap）
│   ├── Project.toml                # Julia 依赖配置（Gridap 0.19.6）
│   ├── src/simulation.jl           # solve_nsfp_euler_sav_fem 核心求解器
│   └── experiments.jl              # 复现第 6 章全部 4 组实验（时间剖分复杂度 + 3 个算例）
├── correction/                     # 第 5 章光滑初值情形独立勘误稿（由 GPT-6.2 Astra 完成）
│   ├── chapter5_smooth_correction.tex / .pdf     # 中文勘误稿（XeLaTeX）
│   └── chapter5_smooth_corrigendum.typ / .pdf    # 英文勘误稿（Typst）
├── nonsmooth/                      # 第 5 章非光滑初值分析、Lean 形式化与 Julia 验证（由 GPT-6.2 Astra 完成）
│   ├── README.md                   # 非光滑分卷详细说明（实现细节、Lean 映射、实验数据解读）
│   ├── chapter5_nonsmooth_analysis.tex / .pdf    # 中文独立数学说明（XeLaTeX）
│   ├── nonsmooth_cn_sav.typ / .pdf               # 英文完整手稿（Typst）
│   ├── lean/                       # Lean 4.24.0 形式化验证工程与 verification.txt
│   └── GradedCNSAV/                # Julia / Gridap 分级 CN–SAV 求解器、测试与 results/
└── .github/workflows/lean.yml      # Lean 4 自动构建与公理审计 CI
```

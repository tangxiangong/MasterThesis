# 二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法

本仓库为硕士学位论文 **《二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法》**（*Numerical methods for the 2D incompressible Navier–Stokes–Fokker–Planck equation*）的完整项目归档，包含论文与答辩幻灯片源码、第 6 章数值实验的 Julia（Gridap）复现代码，以及后续由 **GPT-6.2 Astra** 完成的针对第 5 章 Crank–Nicolson–SAV–FEM 格式的光滑初值勘误（`correction/`）与非光滑初值完整分析、Lean 4 形式化验证及数值实验（`nonsmooth/`）。

## 研究概述

1. **原始学位论文（`thesis/`）**
   - 讨论二维粘性不可压流体中布朗粒子对应的 Navier–Stokes–Fokker–Planck 耦合方程组。
   - 针对非光滑初值（$H^1$ 初值）带来的 $t \to 0$ 弱奇异性，采用局部加密时间网格、离散 Gronwall 不等式与离散 Ladyzhenskaya 不等式，建立了一阶变步长 Euler–SAV–FEM 格式的无条件能量稳定性与最优误差估计，并通过数值实验加以验证。
   - 第 5 章将 SAV 方法推广至光滑初值下 Navier–Stokes 方程的二阶线性外插 Crank–Nicolson–SAV–FEM 格式；第 7 章展望了结合低正则性指数积分子的 SAV 格式、布朗非高斯聚合物扩散模型与两相流体模型。
2. **第 5 章光滑初值勘误（`correction/`，由 GPT-6.2 Astra 完成）**
   - 修正能量耗散项中的梯度与平方、相容误差项的符号和辅助变量的端点平均因子，采用积分余项公式，并在非线性误差估计中使用测试函数的梯度范数。
   - [英文勘误 PDF](correction/chapter5_smooth_corrigendum.pdf) · [Typst 源码](correction/chapter5_smooth_corrigendum.typ)
3. **第 5 章非光滑初值扩展与形式化验证（`nonsmooth/`，由 GPT-6.2 Astra 完成）**
   - 对无散度 $H^1_0$ 初值和 $3/4<\alpha<1$ 的分级网格，满足文中假设的精确和弱无散度空间均在与 $h$ 无关的小步长下具有节点 $H^1$ 稳定性。截至 $t_n$ 的最大联合平方误差与累计耗散之和为 $O(\tau^4\sigma(t_n)^{4\alpha-3})$。额外的加权最大范数与 Stokes 估计以 $\tau^2/h$ 有界为充分条件。Lean 已证明两类空间的无耦合时间误差界。空间误差证明以投影误差方程、连续解正则性、空间逼近和对流项估计为输入。
   - 配套 **Lean 4.24.0 + Mathlib** 形式化证明工程（[本地构建与公理审计记录](nonsmooth/lean/verification.txt)）以及 **Julia / Gridap**（Taylor–Hood 与 Scott–Vogelius 有限元）数值验证包。
4. **两种低正则性指数积分格式（`lri/`）**：研究无滑移边界条件下速度的一阶误差估计。[独立文章](lri/lri_sav_error_analysis.pdf) · [Lean 证明](lri/lean/) · [Julia 包](lri/DirichletLRISAV/)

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
├── correction/                     # 第 5 章光滑初值勘误（由 GPT-6.2 Astra 完成）
│   ├── chapter5_smooth_corrigendum.typ          # 英文勘误稿 Typst 源码
│   └── chapter5_smooth_corrigendum.pdf          # 英文勘误稿 PDF
├── nonsmooth/                      # 第 5 章非光滑初值分析、Lean 形式化与 Julia 验证（由 GPT-6.2 Astra 完成）
│   ├── README.md                   # 非光滑初值结果、形式化范围与数值实验说明
│   ├── nonsmooth_cn_sav.typ / .pdf               # 英文完整手稿（Typst）
│   ├── lean/                       # Lean 4.24.0 形式化验证工程与 verification.txt
│   └── GradedCNSAV/                # Julia / Gridap 分级 CN–SAV 求解器、测试与 results/
├── lri/                            # 两种低正则性指数积分格式的误差分析、Lean 证明与 Julia 实验
└── .github/workflows/              # 两个 Lean 工程的自动构建与公理审计
```

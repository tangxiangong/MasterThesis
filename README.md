# 二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法

本仓库归档了硕士学位论文《二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法》、答辩幻灯片和原数值实验。另有一篇研究二维不可压 Navier–Stokes 方程的独立文章，附带有限元实现、数值结果和 Lean 证明。

| 文章 | 空间离散 | 实验与验证 |
| --- | --- | --- |
| [两种低正则性指数积分格式](lri/lri_sav_error_analysis.pdf) | 以 Bogner–Fox–Schmit 矩形元离散流函数，取旋转梯度得到速度 | [实验复现](lri/DirichletLRISAV/README.md) · [数据](lri/DirichletLRISAV/results/) · [Lean 审计](lri/lean/verification.txt) |

## 研究概述

1. **原始学位论文（`thesis/`）**
   - 讨论二维粘性不可压流体中布朗粒子对应的 Navier–Stokes–Fokker–Planck 耦合方程组。
   - 针对非光滑初值（$H^1$ 初值）带来的 $t \to 0$ 弱奇异性，采用局部加密时间网格、离散 Gronwall 不等式与离散 Ladyzhenskaya 不等式，建立了一阶变步长 Euler–SAV–FEM 格式的无条件能量稳定性与最优误差估计，并通过数值实验加以验证。
   - 第 5 章将 SAV 方法推广至光滑初值下 Navier–Stokes 方程的二阶线性外插 Crank–Nicolson–SAV–FEM 格式；第 7 章展望了结合低正则性指数积分子的 SAV 格式、布朗非高斯聚合物扩散模型与两相流体模型。
2. **第 5 章光滑初值勘误（`correction/`，由 GPT 完成）**
   - 修正能量耗散项中的梯度与平方、相容误差项的符号和辅助变量的端点平均因子，采用积分余项公式，并在非线性误差估计中使用测试函数的梯度范数。
   - [英文勘误 PDF](correction/chapter5_smooth_corrigendum.pdf) · [Typst 源码](correction/chapter5_smooth_corrigendum.typ)
3. **两种低正则性指数积分格式（`lri/`）**：研究无滑移边界条件下速度的一阶误差估计，使用矩形 Hermite 流函数有限元，给出两种格式的局部误差下界及 LRIb 的节点梯度反例。[独立文章](lri/lri_sav_error_analysis.pdf) · [Lean 证明](lri/lean/) · [Julia 包](lri/DirichletLRISAV/)

## 研究与证明的演进

LRI 文章从作者提出的时间格式出发。GPT (6.2 Astra and 6.3 Astra) 参与了数学分析、文稿撰写与修订、Julia 有限元实验和 Lean 形式化证明。GPT 统一了两种格式的阶段分析，并论证了无滑移边界对 LRIb 节点梯度的影响。贡献说明见论文参考文献前。

## 复现 LRI 文章

实验使用 Julia 1.13.5，通过标准库直接组装有限元矩阵。按上表链接依次运行实验，大网格计算一次只启动一个 Julia 进程，等上一项结束再启动下一项，以减少内存占用和磁盘交换。

Lean 工程使用 Lean 4.24.0 和 Mathlib。在 `lri/lean` 中执行下列命令。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

在仓库根目录重新生成文章。数值表格直接读取实验目录中的 CSV。

```sh
typst compile lri/lri_sav_error_analysis.typ
```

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
├── correction/                     # 第 5 章光滑初值勘误（由 GPT 完成）
│   ├── chapter5_smooth_corrigendum.typ          # 英文勘误稿 Typst 源码
│   └── chapter5_smooth_corrigendum.pdf          # 英文勘误稿 PDF
├── lri/                            # 两种低正则性指数积分格式的误差分析、Lean 证明与 Julia 实验
└── .github/workflows/              # LRI Lean 工程的自动构建与公理审计
```

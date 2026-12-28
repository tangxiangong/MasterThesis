# 二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法

本仓库归档了硕士学位论文《二维不可压 Navier–Stokes–Fokker–Planck 方程的数值方法》、答辩幻灯片和原数值实验。另有两篇研究二维不可压 Navier–Stokes 方程的独立文章，分别附带有限元实现、数值结果和 Lean 证明。

| 文章 | 空间离散 | 实验与验证 |
| --- | --- | --- |
| [非光滑初值的分级 CN–SAV](nonsmooth/nonsmooth_cn_sav.pdf) | Taylor–Hood 与 Scott–Vogelius 混合有限元 | [实验复现](nonsmooth/GradedCNSAV/README.md) · [数据](nonsmooth/GradedCNSAV/results/) · [Lean 审计](nonsmooth/lean/verification.txt) |
| [两种低正则性指数积分格式](lri/lri_sav_error_analysis.pdf) | 以 Bogner–Fox–Schmit 矩形元离散流函数，取旋转梯度得到速度 | [实验复现](lri/DirichletLRISAV/README.md) · [数据](lri/DirichletLRISAV/results/) · [Lean 审计](lri/lean/verification.txt) |

## 研究概述

1. **原始学位论文（`thesis/`）**
   - 讨论二维粘性不可压流体中布朗粒子对应的 Navier–Stokes–Fokker–Planck 耦合方程组。
   - 针对非光滑初值（$H^1$ 初值）带来的 $t \to 0$ 弱奇异性，采用局部加密时间网格、离散 Gronwall 不等式与离散 Ladyzhenskaya 不等式，建立了一阶变步长 Euler–SAV–FEM 格式的无条件能量稳定性与最优误差估计，并通过数值实验加以验证。
   - 第 5 章将 SAV 方法推广至光滑初值下 Navier–Stokes 方程的二阶线性外插 Crank–Nicolson–SAV–FEM 格式；第 7 章展望了结合低正则性指数积分子的 SAV 格式、布朗非高斯聚合物扩散模型与两相流体模型。
2. **第 5 章光滑初值勘误（`correction/`，由 GPT 完成）**
   - 修正能量耗散项中的梯度与平方、相容误差项的符号和辅助变量的端点平均因子，采用积分余项公式，并在非线性误差估计中使用测试函数的梯度范数。
   - [英文勘误 PDF](correction/chapter5_smooth_corrigendum.pdf) · [Typst 源码](correction/chapter5_smooth_corrigendum.typ)
3. **非光滑初值的分级 CN–SAV 分析与形式化验证（`nonsmooth/`）**
   - 对无散度 $H^1_0$ 初值和 $3/4<\alpha<1$ 的分级网格，满足文中假设的精确和弱无散度空间均在与 $h$ 无关的小步长下具有节点 $H^1$ 稳定性。截至 $t_n$ 的最大联合平方误差与累计耗散之和为 $O(\tau^4\sigma(t_n)^{4\alpha-3})$。精确无散度情形还覆盖临界分级 $\alpha=3/4$。正时间节点的加权最大范数估计不需要网格耦合，完整离散 Stokes 与时间差分平方和一致有界的充要条件是首步量 $\delta\|B_h(P_hu_0,P_hu_0)\|^2$ 一致有界。Lean 已覆盖这些结论。空间误差证明以投影误差方程、连续解正则性、空间逼近和对流项估计为输入。
   - 第 7.2、7.3 节给出完整强和的最优对数阶。令 $L=\ln(1/h)$。第 10.8 节的固定无界初值满足 $\mathcal S_N\asymp 1+\delta L^{1/3}$，无散度 $H_0^1$ 单位球上的最坏阶为 $1+\delta L$。每个固定初值均有 $\Vert G_1\Vert^2=o(L)$，但要对所有固定初值保证强和有界，允许常数依赖初值时仍须 $\delta L=O(1)$。[固定初值证明](nonsmooth/lean/CNSAV/SharpFixed.lean)和[单位球判据](nonsmooth/lean/CNSAV/SharpCriterion.lean)的解析输入见[形式化范围](nonsmooth/README.md#formal-verification)。
   - 外力使用逐步区间平均。能量稳定性允许时间上的有限测度值载荷与平方可积的对偶载荷叠加。加权正则性条件下保留上述误差阶，覆盖 $f(t)=t^{-q}g$、$0<q<1/2$、$g\in L^2(\Omega)^2$。文中另给出仅有平方可积性时二阶结论失效的反例，以及 [8 组奇异外力和 10 组对偶外力实验](nonsmooth/GradedCNSAV/README.md)。
   - [外力的 Lean 证明](nonsmooth/lean/CNSAV/BodyForce.lean)覆盖离散可解性、能量收支、[区间平均残差、启动及多步误差方程](nonsmooth/lean/CNSAV/ForcedSamples.lean)和[强估计与高频求和](nonsmooth/lean/CNSAV/ForceBounds.lean)。带外力的加权正则性与全局二阶定理在正文中证明，尚未完整形式化。
   - 第 9 节用完整的弱载荷恢复零均值压强。在速度定理的初值、空间和网格条件下，若完整外力满足第 8 节的加权条件（含零外力）且压强有一阶逼近，任意时间区间的压强积分误差为 $O(h+\tau^2)$。附加 Neumann 正则性及文中的压强空间条件后，逐步平均压强在离散时间 $L^2$ 范数下的误差为 $O(\sqrt h+\tau)$。两者均不要求时空网格耦合。[18 组压强实验](nonsmooth/GradedCNSAV/results/pressure.csv)和[压强证明范围](nonsmooth/README.md)已同步。
   - 配套 **Lean 4.24.0 + Mathlib** 形式化证明工程（[本地构建与公理审计记录](nonsmooth/lean/verification.txt)）以及 **Julia / Gridap**（Taylor–Hood 与 Scott–Vogelius 有限元）数值验证包。
4. **两种低正则性指数积分格式（`lri/`）**：研究无滑移边界条件下速度的一阶误差估计，使用矩形 Hermite 流函数有限元，给出两种格式的局部误差下界及 LRIb 的节点梯度反例。[独立文章](lri/lri_sav_error_analysis.pdf) · [Lean 证明](lri/lean/) · [Julia 包](lri/DirichletLRISAV/)

## 研究与证明的演进

两篇文章均从作者提出的时间格式出发。GPT (6.2 Astra and 6.3 Astra) 参与了数学分析、文稿撰写与修订、Julia 有限元实验和 Lean 形式化证明。非光滑初值研究中，GPT 将分级 CN–SAV 的无网格耦合误差证明扩展到弱无散度空间。LRI 研究中，GPT 统一了两种格式的阶段分析，并论证了无滑移边界对 LRIb 节点梯度的影响。两篇文章在参考文献前分别说明贡献。

## 复现两篇独立文章

两套实验使用 Julia 1.13.5。CN–SAV 使用 Gridap 0.20.12，LRI 使用 Julia 标准库直接组装有限元矩阵。按上表链接依次运行实验，大网格计算一次只启动一个 Julia 进程，等上一项结束再启动下一项，以减少内存占用和磁盘交换。

两套 Lean 工程使用 Lean 4.24.0 和相同的 Mathlib 提交。分别在 `nonsmooth/lean` 和 `lri/lean` 执行下列命令。依赖可以共享，各自的构建产物和审计记录独立保存。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

在仓库根目录重新生成文章。两篇文章的数值表格均直接读取各自实验目录中的 CSV。CN–SAV 的曲线使用同目录下由绘图脚本生成的 PNG。

```sh
typst compile nonsmooth/nonsmooth_cn_sav.typ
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
├── nonsmooth/                      # 分级 CN–SAV 非光滑初值分析、Lean 形式化与 Julia 验证
│   ├── README.md                   # 非光滑初值结果、形式化范围与数值实验说明
│   ├── nonsmooth_cn_sav.typ / .pdf               # 英文完整手稿（Typst）
│   ├── lean/                       # Lean 4.24.0 形式化验证工程与 verification.txt
│   └── GradedCNSAV/                # Julia / Gridap 分级 CN–SAV 求解器、测试与 results/
├── lri/                            # 两种低正则性指数积分格式的误差分析、Lean 证明与 Julia 实验
└── .github/workflows/              # 两个 Lean 工程的自动构建与公理审计
```

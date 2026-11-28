# 非光滑初值的分级 CN–SAV 格式

原文是 [nonsmooth_cn_sav.typ](nonsmooth_cn_sav.typ)。[Lean 工程](lean/)使用 Lean 和 Mathlib 4.24.0。[Julia 工程](GradedCNSAV/)在单位正方形上用 Gridap 组装有限元弱式，并允许传入其他二维三角网格、初速度、黏性、阻尼和时间节点。

## 数值格式如何实现

速度取齐次 Dirichlet 连续二次元。Taylor–Hood 配连续一次压力，Scott–Vogelius 配不连续一次压力，并将每个原三角形按重心三分。压力均取零均值。初始速度由带离散散度约束的质量矩阵问题得到。试验网格按西南–东北对角线剖分，记录的直径为 `sqrt(2)/m`。

前两步取 θ=1、Y=上一步速度、β=exp(γtₙ)。以后取 θ=1/2，Y 按相邻步长比外推，β 在时间中点取值。写 c=θk，Q 和 Σ 为速度和标量的阶段值。Gridap 组装的三场弱式对每个速度、压力和全局常数测试函数 (v,q,r) 满足

```text
(Q,v) + cν(∇Q,∇v) − (p,div v) − (q,div Q)
  + cβ [Σ b(Y,Y,v) − r b(Y,Y,Q)] + (1+cγ)Σr
  = (Uold,v) + Sold r.
```

`method=:coupled` 用 `MultiFieldFESpace`、`ConstantFESpace` 和 `AffineFEOperator` 直接求解这个方程。压强乘子吸收了时间尺度。两个纯标量项在区域上积分时除以区域面积。`method=:elimination` 用一次稀疏 LU 分解处理两个 Stokes 右端，再按原文的正分母求 Σ。两种方法使用相同的反对称三线性形式。[弱式与求解器](GradedCNSAV/src/GradedCNSAV.jl)

`method=:endpoint` 是同一消元格式的端点实现。将第一列 Stokes 右端改为 `M Uold − (1−θ)kν K Uold`，直接恢复满足散度约束的新端点。对属于离散无散空间的上一步速度，阶段结果与原公式代数等价。在速度衰减很多个数量级的实验中，这可避免中点反推端点时把已有的散度误差逐步反号保留下来。

```julia
using GradedCNSAV
model = square_mesh(16; pair=:TH)
fe = discretize(model, initial_velocity; pair=:TH)
r = evolve(fe, graded_grid(64,5); ν=1.0, γ=1.0)
uh = velocity(fe,r.u)  # Gridap FEFunction
```

## 复核和运行

在 `lean/` 下执行

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake update
lake build
lake env lean Audit.lean
```

在 `GradedCNSAV/` 下执行

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. test/runtests.jl
julia --project=. experiments.jl energy
```

在停止 Julia 前，重命名后的包有一次完整的 131 项通过记录；最后追加的精度复核和复测按要求中止。

实验入口还接受 `time`、`grading`、`scalar`、`coupling`、`strong`、`resolution`、`spatial-screen`、`space`。完整空间参考从 m=128 开始，并需在更细网格求解。六组强稳定性实验分别保存在两份按网格分组的 CSV 中。完整耦合扫描已留存 Taylor–Hood 的 m=16、32、64 和 Scott–Vogelius 的 m=16、32。Scott–Vogelius 的 m=64 已有 N=8 切片，完整扫描按要求停止。两类有限元的回归测试使用 32 倍初值及非单位 ν、γ，逐步核对消元、端点和三场弱式的速度、标量、联合能量及散度约束。

## 从非光滑初值到二阶误差

1. 令 w 为离散无散速度空间上的半离散解，s(t)=exp(−γt)。对 w 的方程求导两次，用 t、t²、t³、t⁴ 分别测试一阶、二阶时间导数的质量能量与刚度能量。固定 h 时轨道光滑，正次幂权重消去了初始边界项。最终得到 ‖w‖₁ 有界、‖w′‖₁ ≲ σ⁻¹、‖w″‖₁ ≲ σ⁻²，其中 σ(t)=min(1,t)。
2. 前两个 BE 步只用 ‖w‖₁ 有界，两个残差均为 O(1)。每步的残差平方乘步长后共贡献 O(δ)。分级令 δ=O(τ^κ)，κ>4，使这一项落入 O(τ⁴) 预算。第一个启动步的耗散还给出 ‖e¹‖₁ 有界，可直接控制第二步使用的显式对流。
3. 常规步上先对半离散 ODE 作区间积分，再估计梯形、中点和外推缺陷。βₙ 与精确标量阶段值之积为 cosh(γkₙ/2)，其偏离 1 的部分也进入速度残差。两个残差均由 C kₙ² σ(tₙ₋₂)⁻² 控制；平方乘 kₙ 后，分级把总和化为 τ⁴ 乘以在零点形如 t^(4α−4) 的积分。可积当且仅当 α>3/4。
4. 对速度和标量误差方程分别用对应误差阶段值测试，数值对流与标量误差的交叉项完全抵消。把剩余的对流差分解成 B(d,X)+B(X,d)−B(d,d)。前两项可用精确外推速度 X 的平滑估计控制；只有最后一项需要 h^(−χ)‖d‖² 的逆估计。精确无散时 χ=1，弱无散时 χ=1+ε。先定 Gronwall 常数和归纳半径，再选择 τ²≤c h^χ 的 c，逐节点闭合归纳。
5. 得到离散速度和标量的联合平方误差 O(τ⁴) 后，取平方根给出节点 O(τ²)。总速度误差另外加上半离散空间误差 C h² σ(tₙ)^(−1/2)。强稳定性再用已证时间误差控制显式负载，对速度式以 AₕQₙ 测试，最后由两条更新方程估计离散时间导数。CN 步得到 AₕQₙ，即中点速度的 Stokes 像。

## Lean 主定理和验证范围

最终源码在 Apple Silicon 上使用 Lean 4.24.0 运行了全量构建和公理依赖审计。审计覆盖 1003 个项目声明，其中包含 771 个定理及工具生成的定理声明；公理依赖为 propext、Classical.choice 和 Quot.sound。[实际验证输出](lean/verification.txt) · [审计代码](lean/Audit.lean)

从 `CNSAV.main_on_explicit_mixed_mesh` 开始阅读。定理先固定终止时间、黏性、阻尼、分级指数、初值范数和统一空间常数，再选耦合常数 c 与误差常数 M；随后才量化有限元空间、h 和时间节点数。因此同一对常数适用于整族离散问题。此入口的 N 是 CN 步数，总步数为 N+2；Julia 实验中的 N 按论文表格计入两个启动步。[总入口](lean/CNSAV/PaperTheorem.lean)

总入口从连续无散初值的正交投影构造半离散解和数值轨道，证明数值解直到终点唯一，并给出以下界。

| 原文结论 | 形式化结果 |
|---|---|
| 联合能量 | 对所有正步长成立。BE 包含端点增量耗散，CN 包含中点耗散 |
| 时间误差 | 每个节点的联合平方误差加全程的速度和标量误差耗散和为 O(τ⁴) |
| 总速度误差 | 使用外部半离散空间误差后，得到 O(τ²+h²σ(t)⁻¹ᐟ²) |
| 强稳定性 | 节点 H¹ 和标量界、σ(t)¹ᐟ² 加权 L∞ 平方界，以及阶段 Stokes 像和离散时间导数的平方求和界 |

时间误差和强稳定性使用 τ² ≤ c h^χ。精确无散分支取 χ=1；一般混合元分支对固定 0<ε≤1/2 取 χ=1+ε。平滑界、逐步残差、归纳半径和显式负载总和由证明推导。[一般分级网格的主定理](lean/CNSAV/FiniteElementTheorem.lean)

| 原文步骤 | Lean 推导 |
|---|---|
| 混合有限元空间 | Fortin 保持压力测试，混合 Stokes 与 Ritz 弱式消去压力，正交投影在能量范数下稳定。离散插值、Hölder 和 Green 公式给出对流估计。[混合提升](lean/CNSAV/FortinLift.lean) · [积分配对](lean/CNSAV/HolderPairings.lean) · [两个散度分支](lean/CNSAV/FiniteElementSpatial.lean) |
| 显式网格 | 两步等长启动、实际最大步长 τ、τ 与 T/(N+2) 同阶、δ 与 τ^κ 同阶、相邻步长比和节点可比性。[ExplicitMesh.lean](lean/CNSAV/ExplicitMesh.lean) |
| 格式与可解性 | 有限维单射推出满射，Schur 分母严格为正；端点与阶段构成双射，递归构造全轨道。速度、标量同时测试后得到能量恒等式。[Discrete.lean](lean/CNSAV/Discrete.lean) · [TrajectoryExistence.lean](lean/CNSAV/TrajectoryExistence.lean) |
| 初始层 | 固定 h 的动能排除有限时间逃逸；半离散方程求导两次，积分因子与四层权重给出一致平滑界。[ODEContinuation.lean](lean/CNSAV/ODEContinuation.lean) · [Smoothing.lean](lean/CNSAV/Smoothing.lean) |
| 一致性 | 梯形、中点及外推积分核，Banach 空间误差界，质量对偶残差、cosh 标量因子及加权求和。[Kernels.lean](lean/CNSAV/Kernels.lean) · [Sampled.lean](lean/CNSAV/Sampled.lean) · [ResidualBudget.lean](lean/CNSAV/ResidualBudget.lean) |
| 联合误差 | 共同初值与两步 BE 方程给出启动预算；对实际弱式作差，消去对流项，用双历史递推和分级网格闭合 Gronwall 归纳。[启动阶段](lean/CNSAV/StartupSamples.lean) · [时间主链](lean/CNSAV/Temporal.lean) |
| 强稳定性 | 从时间误差控制节点和显式负载，以 AₕQₙ 测试速度式，再由两个更新式控制时间导数。[StrongBounds.lean](lean/CNSAV/StrongBounds.lean) · [MainStability.lean](lean/CNSAV/MainStability.lean) |
| 非光滑初值 | 对 β=7/4 的初值计算三个导数，验证零边界、散度、有界性、一阶偏导平方可积，并用 Fubini 与幂函数判据证明 ∂xx u₂ 平方不可积。[InitialDatum.lean](lean/CNSAV/InitialDatum.lean) |

### 明确的输入和外部定理

- **区域与空间族。** 正则准均匀网格上的逆估计、散度保持的 Fortin 逼近与稳定性、Dirichlet Stokes 正则性、混合 Stokes 投影精度按原文作为假设。具体空间族通过速度与压力测试、质量与能量嵌入及其范数常数接入。原文对元对的 inf-sup、压力近似要求用于保证上述混合空间和外部空间误差定理的适用性。[混合弱式输入](lean/CNSAV/FortinLift.lean) · [空间接口](lean/CNSAV/FiniteElementTheorem.lean)
- **连续分析。** Poincaré、二维 Sobolev 嵌入、Gagliardo–Nirenberg 插值以及零迹场的分部积分公式按连续形式给出。三因子 Hölder 通过 Mathlib 应用于实际积分。数值初值使用标准 Sobolev 刻画：内点经典偏导同弱偏导一致；在 Lipschitz 方域上，具有零迹的 H¹ 函数属于 H¹₀。[积分配对](lean/CNSAV/HolderPairings.lean) · [离散插值推导](lean/CNSAV/StokesLift.lean)
- **ODE 存在和延拓。** `FiniteODEContinuation` 明确表示有限维光滑向量场的 Picard–Lindelöf 唯一性及有界轨道的延拓准则。这个外部命题按参数传入。对本文向量场的光滑性、有限时间不逃逸和时间导数的构造由 Lean 核验。参见 Teschl 第 2 章第 2、6 节及推论 2.16。[作者公开教材](https://radon.mat.univie.ac.at/~gerald/ftp/book-ode/) · [形式化接口](lean/CNSAV/ODEContinuation.lean)
- **半离散空间误差。** Hill–Süli 定理 4.5 是 `HillSuliSpatialError` 的来源，给出 L² 初值投影下的半离散速度演化误差。原文献的区域条件包括凸多边形或 C² 边界，本文单位正方形满足凸多边形条件。对仅以 Stokes 正则性描述的其他区域，总误差结论明确要求相应的外部空间误差估计。[Hill–Süli](https://doi.org/10.1093/imanum/20.4.633) · [外部命题](lean/CNSAV/External.lean)
- **相关文献。** Li–Ma–Wang 的引理 3.2 和 2.2 对应离散插值与半离散平滑性，本工程包括提升和加权能量推导。Guzmán–Neilan 给出 Alfeld 细分上散度自由元对的理论背景。[Li–Ma–Wang](https://doi.org/10.1007/s10915-021-01588-8) · [Guzmán–Neilan](https://doi.org/10.1137/17M1153467)

积分核使用连续二阶导数保证 Bochner 积分可积。一般函数仅有二次可微性时仍需给出二阶导数的可积性。本文实际使用的固定 h 半离散轨道是光滑 ODE 的解；统一误差常数使用正时间步区间上的导数界。[积分核](lean/CNSAV/Kernels.lean)

## 实验数据如何解读

[结果目录](GradedCNSAV/results/)存放实际输出。时间参考从每段八等分开始，每次倍增，并对终点和最大节点两个范数分别与该研究最小非零误差的 5% 比较。`prev_*` 和 `change_*` 给出两次连续的参考解变化。带有 `*_reference_pass` 列的表明确记录每个范数是否过线。`time_TH_32_5_subset` 的验证范围仅为 N=32、64。`pilot` 为 m=4 的小规模运行。标量参考是精确的 exp(−t)。

空间初筛把粗网格二次函数延拓到包含它的细网格，在细网格质量范数中计算差异。在 `spatial_screen.csv` 中，m=128、t=1/4 的参考从 32 加到 64 步，速度变化为 1.18×10⁻⁷，超过该处同一步数的粗细网格差。初筛数值不能用来发布空间阶。`resolution.csv` 记录 N=32 时初值积分阶数及线性求解迭代改进的独立敏感性实验。追加的误差表精度复核按要求停止，没有纳入结果。

`M_inf` 在三角形内及边上使用嵌套采样，每个端点连续两次加密后最大平方范数相对变化小于 0.001。`J_A` 用带散度约束的质量 Riesz 问题计算。所有观测量的定义以论文为准。


### 默认时间实验的实测结果

Taylor–Hood，m=32，κ=5。参考序列每个试验区间细分 128 次，终点和最大节点两项均通过文稿的两次连续加密检查。相邻阶按实测最大时间步计算。[原始数值与两次参考变化](GradedCNSAV/results/time_TH_32_endpoint.csv)

| N | τ | 终点速度误差 | 最大节点速度误差 | 速度阶 | 最大标量误差 | 标量阶 |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 0.134916 | 1.8552e−7 | 4.4159e−5 | — | 2.4004e−4 | — |
| 64 | 0.072432 | 7.1399e−11 | 1.2039e−5 | 2.090 | 6.5625e−5 | 2.085 |
| 128 | 0.037590 | 1.0914e−14 | 3.1465e−6 | 2.046 | 1.7174e−5 | 2.044 |
| 256 | 0.019157 | 3.4348e−15 | 8.0461e−7 | 2.023 | 4.3941e−6 | 2.022 |

16 组能量计算的最大累计相对缺陷为 2.00e−15，全部测得 G₊=0。在 m=16、32、64 上两类元对的加权最大范数诊断 M∞ 均在 2.4818e−5 至 2.4845e−5 之间。三个网格上的实测值不能单独证明对所有网格成立的强稳定性。[能量数据](GradedCNSAV/results/energy.csv) · [能量曲线](GradedCNSAV/results/energy.png)

在 m=64 上，四个时间分辨率也通过相同的参考检查，最细两级的速度和标量阶分别为 2.023 和 2.022。因为阈值取四级中最小的非零误差，各级所需的参考加密次数可以不同。[m=64 时间结果](GradedCNSAV/results/time_TH_64_verified.csv)

四个时间层级对最大节点速度误差的双对数拟合阶分别为 κ=1 时 0.840、κ=3 时 2.484、κ=5 时 2.051、κ=6 时 2.066。κ=1 和 3 是文稿充分分级范围以外的比较。这里的拟合使用实测 τ，所有曲线都通过两次连续参考加密检查。[分级曲线](GradedCNSAV/results/grading.png) · [拟合数据](GradedCNSAV/results/grading_fits.csv)

在包目录运行 `julia --project=plots -e 'using Pkg; Pkg.instantiate()'` 安装绘图环境，再运行 `julia --project=plots figures.jl`。脚本使用 CSV.jl 读取实测数据，用 Julia 计算拟合阶，以 Plots.jl 的 GR 后端生成两幅 PNG。空间继续加密时只保留参与跨网格比较的 P2 空间、速度和质量矩阵；相邻步的 Stokes 分解可以作为当前矩阵的预条件器，用实际矩阵残差检查每个右端，未达到容差时重新分解。默认求解仍可通过 `reuse_fraction=0` 使用直接分解。

### 计算节点上的完整空间参考

本机交付 `spatial_screen.csv` 中 m=8、16、32、64 相对 m=128 的实测差异及时间加密敏感性。完整空间阶按约定在计算节点上验证。将整个 `GradedCNSAV/` 目录复制到节点，在该目录安装锁定的依赖后，可将两个观测时刻提交成独立的原生 Julia 作业。

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. experiments.jl space-quarter
julia --project=. experiments.jl space-final
```

两个入口分别写 `results/space_8_16_32_64_t0.25.csv` 和 `results/space_8_16_32_64_t1.0.csv`，可并行提交。程序先检查 m=128 的时间不确定度，随后按需加入 m=256、512 或更细参考；时间变化和连续两次空间参考变化均通过 5% 判据才输出空间阶。进度日志报告当前 N、参考 m、时间变化和阈值。每个作业默认单线程 BLAS，可通过 `CNSAV_BLAS_THREADS` 配置作业已分配的 BLAS 线程数。节点环境与队列由实际调度器决定。

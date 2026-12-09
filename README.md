# Zero density for general uniformity conditions — Lean development

对应论文：**Zero Turán density under general uniformity conditions**，Heng Li、Xizhi Liu。

定理 1.1 的 [Palomar 提交工程](palomar/README.md) 包含独立的 Challenge、已证明的 Solution、固定依赖和提交元数据。该工程从 `palomar/` 构建。

本版中文说明见 [一般零密度主定理的完整形式化](docs/CHARACTERIZATION_20261209_ZH.md)。上一检查点见 [一般 head selector 与真实克隆合并](docs/HEAD_SELECTOR_PROGRESS_20261209_ZH.md)；位置选择器、着色 Ramsey 和必要方向的历史记录保留在 `docs/` 中。

这是该论文的形式化工程。目标使用用户上传的 Stage 10 工程中的原生 `GeneralUniformTuran.density`。**一般主定理的两个方向均已完成：`GeneralUniformTuran.characterization` 是原目标 `CharacterizationStatement` 的证明。** 左边保留实际有限禁图自由宿主上的密度上确界，右边保留实际共享面上的分层定义。

本轮完成辅助宿主的全部匹配前缀归纳、一般 FaceLayered 乘积嵌入、实际正则地址的成功概率，以及强正则性参数的最终装配。完整充分方向先选择全部常数，再对任意足够大的原生稠密宿主构造 `F` 的普通注入副本。没有把正则性、补全概率、选择成功或副本存在作为额外证书假设。

`Targets.lean` 保留原来的目标定义；`Characterization.lean` 实际构造其证明。必要方向由 `faceLayered_of_density_zero` 给出；充分方向由 `NativeSufficiency.density_eq_zero_of_faceLayered` 给出。两个方向最终合并为 `density_zero_iff_faceLayered`，并据此证明原目标。

## 已证明的主定理

对 `r ≥ 2`、只含真子集的测试族 `S` 和至少有一条边的有限 `r` 一致超图 `F`，已经证明

```lean
density S ({⟨n, F⟩} : UniformTuran.ForbiddenFamily r) = 0 ↔ FaceLayered S F
```

左边是实际有限禁图自由宿主上的上确界。右边记录一个顶点次序、实际面的标签以及不同完整边模式的分层次序。共享的实际面只对应一个变量；新头标签不得出现在同层输入或此前任何坐标中。

主入口为：

```lean
GeneralUniformTuran.characterization : GeneralUniformTuran.CharacterizationStatement
```

底层等价 `density_zero_iff_faceLayered` 实际上不需要 `ProperTests S`；原目标仍照常保留这一条件。`Checks/Characterization.lean` 同时展开核查原目标、原始上确界和充分方向的全部渐近量词。

## 已证明的主要内容

| 内容 | 模块或定理 |
| --- | --- |
| 测试下闭包、输入与头面、置换以及极大测试约化 | `TestSystem`、`DensityInvariance` |
| 真实宿主密度、可容许参数及上确界；零密度与有限宿主强制包含的等价 | `Density` |
| 与上传综述的原生 `Dense`、`Admissible`、`density` 完全等价 | `SurveyDensityBridge` |
| 按分层顺序贪心赋色，保留此前已赋颜色 | `TypedArray.Layering.admits` |
| 存在补全与一个统一正补全比例下界的等价 | `TypedPalette.hasPositiveCompletion_iff_uniform_fraction` |
| 论文 Q1、Q2、完整块依赖图无环的分区判据 | `TypedArray.layering_iff_acyclic_rowPartition` |
| 无输入时的显式有限通用调色板及分层等价 | `EmptyInputs` |
| 实际有限树调色板的构造、正补全性及完整通用性提取 | `TreePalette`、`TreeExtraction` |
| 截断颜色数稳定、有限游走和数值树运输，实际推出分区无环 | `TruncationPlateau`、`TreeRestrictions`、`TreeTransport`、`FiniteWalks` |
| 论文的置换输入面与树调色板 mask 系统的对应 | `FaceMasks` |
| 同一个有限调色板排除所有顶点次序；分层与全部正补全有限调色板赋色的充要条件 | `faceLayered_iff_admits_every_finite_palette` |
| 任意普通注入副本的排序与实际面颜色拉回；实际禁图性 | `PaletteCopyTransfer` |
| 在实际物理面变量上更新一个面，其余不同阶数的面均冻结 | `MixedRankGeometry` |
| 不同阶数颜色的共同有限字母表、实际宿主与原 typed palette 的赋色 | `MixedRankAlphabet`、`MixedRankHost` |
| 所有正真子面阶数的条件集中与共同着色，包含一阶面 | `MixedRankProbability`、`MixedRankRandomSlices` |
| 实际切片、原始测试关系与全宿主密度之间的计数连接 | `MixedRankSliceGeometry`、`MixedRankSliceBridge`、`MixedRankCounting` |
| 正补全有限调色板的实际稠密宿主实现 | `MixedRankRealization.paletteRealization` |
| 非分层推出原生密度严格为正；主定理无条件的必要方向 | `positive_density_of_not_faceLayered`、`faceLayered_of_density_zero` |
| 近似矩假设推出 `1/M + 4ℓε` 的逆拆分估计 | `ApproximateSplitting` |
| 真实 DHJ 概率选择、保序注入与全部真子面颜色保存 | `SelectorDHJ`、`ConsecutiveSelector`、`SelectorOrder`、`SelectorFaceColors` |
| 任意指定最大面阶数的有限有序着色 partite Ramsey 引理 | `PartiteColoredRamsey` |
| 有限有序着色结构的真实共享核心拼接、逐投影迭代与初始模板 | `ColoredStructures`、`PartiteAmalgamation`、`ProjectedColoredCore`、`ColoredCanonicalStep`、`ColoredRamseyTemplate` |
| 一般有序面着色 Ramsey，无 Ramsey 假设；任意有限类型族的同时版本 | `ColoredRamsey.exists_colored_ramsey`、`exists_embedding_colored_ramsey`、`exists_finitely_colored_ramsey` |
| 对所有相关诱导类型的完整配置联合律，同时控制总变差及 `[0,1]` 测试函数 | `ColoredLaw.exists_colored_law_canonization` |
| 任意相关事件的固定一对正交叠，无独立性假设 | `IntervalOverlap` |
| 有序区间的实际 `N` 重复制；每个单块、每对块保留指定的全部面颜色 | `FaceColoringGlue`、`IntervalReplication` |
| 宿主与正下界先于分布选定的真实副本事件、限制与继承接口 | `SelectorModel` |
| 共同有序扩张、Ramsey 同质化和正交叠合成实际区间复制选择器 | `ColoredJointExtension`、`IntervalSelector` |
| 不共边的相邻顶点交换保持实际分布性质；明确的有限顶点适配 | `AdjacentSwapStructure`、`SwapSelector`、`FiniteSwapSelector` |
| 有限交换终止，以及任意逐边保序等价映射下的有色图选择器 | `FiniteOrderRepair`、`FinitePermutationRepair`、`DistributionOrderInvariance` |
| 原 `PositionConsistent 1` 条件下的一般有序着色概率选择器，包含孤立点和空图 | `PositionPartiteModel.distributionProperty_of_positionConsistent` |
| 同一个副本上有限族图分别具有统一正概率，无交集概率结论 | `SimultaneousSelector` |
| 实际克隆块、共同模式保持、所有拆点排列变体的同时概率下界 | `CloneStructures`、`CloneSplitting`、`CloneSelector` |
| 同型实际副本事件的概率比较，使用原分布的实际限制 | `ColoredCopyCanonization` |
| 一次合点的 `ℓ²/M + sqrt(1/M + 4ℓε) + η` 损失；测试变量可以相关 | `InverseSplittingStep` |
| 任意大克隆块中所有无碰撞放置的统一正下界，初始常数先于克隆数选定 | `CloneInjectionFactor`、`ClonePlacementSelector` |
| 同一个、两个候选克隆的实际源图；由 canonization 推出真实行事件的近似二阶矩 | `CloneLawComparison`、`CloneMomentComparison`、`CloneLocalModel` |
| 全候选行的实际 head shadows 不交；不同位置可以使用不同 physical clones | `CloneHeadGeometry`、`CloneRowIndependence` |
| 自然 head-independent law、真实 actual-face product 实例和 colored restriction 继承 | `HeadIndependentLaw`、`HeadIndependentRestriction` |
| 实际事件分解、单顶点合并与全顶点有限归纳，无额外矩证书 | `ClonePlacementModel`、`CloneMergeEvents`、`CloneMergeStep`、`CloneMergeInduction` |
| 完整合并后保留一半初始正下界，参数先于宿主和分布选定 | `CloneErrorBudget.exists_parameters` |
| 一般 head selector，存在一个固定保序保色副本且整份边集共同成功概率为正 | `HeadSelector.exists_copy_bound` |
| 实际独立面变量与局部 head rules 的 selector，无 head-independence 前提 | `HeadSelector.exists_product_copy_bound` |
| 保色副本只读取真实匹配边；直接在原始面乘积空间上的共同成功概率 | `PatternCopies`、`HeadSelector.exists_product_rule_bound` |
| 上闭 heads 与共同模式推出实际不同位置类的 mixed-rank shadows 不相交 | `HeadShadowGeometry`、`HeadShadowGenerator` |
| 从 freshness 导出曝光次序、原面变量局部核的条件边缘、旧事件保持 | `LayeringStages`、`ProductExposure`、`LayeredProductModel` |
| 冻结旧变量后，原始 full-face kernels 的当前位置类整向量相互独立 | `LayeredHeadIndependence` |
| 原始测试族精确实现全部输入面条件；raw/crossing 元组的真实计数 | `InputCylinder`、`RegularityCompletion` |
| native density 到 `d/4` 补全概率、加权坏事件转换与全局自适应清理 | `HostCompletionRepair` |
| 任意 input downset 的真实 native address cells，精确 cover/disjoint 及原生计数 | `PositionAddresses`、`AddressInputCells` |
| 独立 head 采样到原生补全的实际双射与概率恒等式；直接 native `d/4` 下界 | `MaskCompletionSampling`、`AddressSamplingBridge` |
| singleton/numeric 坐标的分解，含任意大小的 ambient actual-face 载体 | `FaceCoordinateSplit`、`ActualFaceCoordinateSplit` |
| 真正 actual-face 乘积上的当前层核下界，含置换 input mask | `AddressFaceProduct.current_native_edge_lower_permuted` |
| 原生不规则体积界推出 `2σ` 地址概率及自适应全局清理 | `NativeAddressAvoidance` |
| 乘积宿主的 cellDensity 与原生 sigma 宿主 top-polyad density 严格相等 | `AddressCellDensity` |
| 全局 actual-face 乘积与原生地址实验严格相同，清理使用同一共享面变量 | `GlobalFaceProduct` |
| 从已选成功规则地址构造实际 retained-copy 并提升到原宿主中的真副本 | `NativeSelectedEmbedding` |
| 任意测试族的顶点删除误差，包含没有被测试覆盖的位置 | `DensityRestriction` |
| 空头面时主定理的完整充要条件，使用原生密度 | `NoHeads.characterization` |
| 辅助结构中全部匹配模式边的前缀事件与真实旧变量曝光 | `AuxiliaryPatterns`、`AuxiliaryExposure`、`AuxiliaryPrefix` |
| 冻结旧面后的实际 head 独立律及单边补全，接入一般 selector | `FrozenHeadLaw`、`AuxiliaryCompletion`、`AuxiliaryStageSelection` |
| 对任意辅助目标归纳，保留全部旧匹配边，完成统一正概率乘积嵌入 | `AuxiliaryProduct.exists_auxiliary_product_bound` |
| FaceLayered 推出原图普通副本的共同成功概率，全部实际面变量共享 | `AuxiliaryProduct.exists_faceLayered_product_bound` |
| 实际原生补全与完整乘积模型的连接，无预设副本成功概率 | `AuxiliaryProduct.exists_native_product_selection` |
| 一般测试族的整除删点、参数顺序和强正则性完整调用 | `NativeSufficiencyParameters`、`NativeSufficiency.faceLayered_forces` |
| 一般充分方向，以及原生密度和原目标的完整充要条件 | `NativeSufficiency.density_eq_zero_of_faceLayered`、`density_zero_iff_faceLayered`、`characterization` |

`NoHeads.characterization` 的零密度方向来自已证明的强正则性和完整层刻画；没有从分层条件恒真反推零密度。它对任意一致度 `r ≥ 2` 成立。`NoHeads.density_zero` 还适用于任意非空、每个成员有边的禁止族。

完整的有限组合结论为

\[
\mathrm{FL}_{\mathcal S}(F)
\quad\Longleftrightarrow\quad
\text{每个正补全有限调色板都能在某个顶点次序下给 }F\text{ 赋色}.
\]

反向的证明实际构造一个预先固定的调色板，排除 `F` 的全部顶点次序。树色提取采用相邻截断层稳定的分区：先由有限基数找到稳定层，再从树的祖先数值互异推出依赖图无环，最后调用已经证明的分区判据。任意 admitted array 的变量数只需不超过树深度，分区、稳定层和无环性均在证明中构造。

本版本以全部顶点位置置换索引 mask，重复 mask 可能产生重复 role；无输入的调色板还留有一个默认标签。因此这里证明正补全及所需刻画，没有声称复现论文列出的具体调色板密度常数。

逆拆分模块实际证明

\[
\mathbb E(U_M-V_M)^2\leq\frac1M+4\ell\varepsilon,
\qquad
|\mathbb E(ZU_M)-\mathbb E(ZV_M)|
\leq\sqrt{\frac1M+4\ell\varepsilon}.
\]

其假设是整行向量相互独立、各项在 `[0,1]` 内、对角与非对角二阶矩在规定误差内。测试变量 `Z` 可以与各行相关。近似矩估计本身在此模块中展开证明，并非直接作为三个最终乘积估计输入。

## 上传的 Stage 10 工程如何复用

原包为 `general-uniform-turan-lean-stage10-verified(1).zip`，对应 *On possible Turán densities under general uniformity conditions*。首阶段原样复用了以下文件：

- `Foundations/TestSystem.lean`；
- `Foundations/Density.lean`；
- `Adapters/OrderedCounting.lean`；
- `Adapters/CompleteLayer.lean`。

本次又原样接入 17 个概率、条件平均和实际计数模块，目前共 21 个原样复制模块、4,997 行，均已在当前 Lean 版本重新编译。逐文件 SHA-256 见 `docs/survey-copied-source-manifest.json`，首阶段说明保留于 `docs/SURVEY_REUSE.md`。上传的原工程保持原状；本轮没有重做其全部 984 个文件的验收。

一般固定阶数的随机宿主和正则抽取接口、全阶地址到 dependent face profile 的接口也已完成源码审查。`docs/STAGE10_REUSE_AUDIT.md` 保留最初的闭包和适配分析。混合阶数随机实现已通过新的几何、概率及宿主装配完成；一阶面通过将排序指示保留在条件切片函数中处理。充分方向继续复用原生正则地址、计数和不规则 carrier；联合律近似齐次化复用了旧工程已经证明的概率网格 `meshColor`，再接上本工程新证明的一般着色 Ramsey。本轮又复用了原 uniform-turan 工程的纯组合有限重排引理和独立均匀采样碰撞界。

## 验证方式

工具链固定为 Lean `4.36.0`，依赖提交记录于 `lake-manifest.json`。使用 `elan` 安装固定工具链，或将 `GENERAL_UNIFORM_LEAN_BIN` 设为该版本的可执行文件目录。

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 scripts/lake.sh update
mapfile -t mathlib_imports < scripts/mathlib-imports.txt
scripts/lake.sh exe cache get "${mathlib_imports[@]}"
scripts/lake.sh build
python3 scripts/verify.py
```

`scripts/lake.sh update` 会应用已记录的两处 Lean 版本兼容补丁。它们仅涉及旧依赖中的多余 tactic 和递归分支名称，不改变数学定义、假设或结论。原样迁移的 21 个 Stage 10 文件没有修改。依赖出处和本地重编结果见 `docs/DEPENDENCY_STATUS.md`。

验收包括源码占位证明扫描、完整工程构建、独立展开的数学陈述核对，以及按模块来源收集的传递公理检查。只允许 `propext`、`Classical.choice`、`Quot.sound`。源码在验收前后需保持相同 SHA-256。

公理检查与陈述核对承担不同工作：前者检查证明是否依赖额外公理；后者核对实际证明的假设和结论。主定理的完成依据是已经构造并检查了 `characterization : CharacterizationStatement`，并非只检查了目标的定义。

最新统一验收已通过：173 个 Lean 文件、29,283 行；完整构建 7,372 jobs；本地零 warning；包含 private declarations 的依赖闭包共审查 6,622 个声明。183 个源码、配置和脚本文件在验收前后完全一致。精确记录和日志见 `verification/verification.json` 与本版中文报告。历史检查点的计数仅记录其当时版本。

## 两个方向如何闭合

已经证明 `PaletteRealization S`：对每个正补全有限调色板，先取一个固定 `d>0`，再对每个正误差和阶数下界构造实际稠密且 palette-colored 的宿主。因此 `¬FaceLayered S F → 0 < density S {F}` 以及 `density S {F} = 0 → FaceLayered S F` 均为无条件定理。

这个定性实现没有声称逐字复现论文的精确最小补全度或 `C n^(-1/4)` 高概率误差率。当前结果已足以证明零/正密度的必要方向。

充分方向 `FaceLayered S F → density S {F} = 0` 现已完成：

1. 对任意辅助目标结构做归纳，构造 `K_i(J)=K_{i-1}(A_i(J))`。固定旧变量后，head selector 选择当前层副本；复合嵌入保留辅助结构此前全部匹配模式边。所得宿主大小和正概率下界先于实际字母表、分布和 kernels 选定。
2. 将实际原生地址的 `d/4` 补全下界代入，得到同一面变量样本中的普通 `F` 副本成功概率。由于副本允许依赖样本，清理同时覆盖全部候选边。
3. 先选候选大小和概率下界，再选簇数与正则性容差，调用已经证明的强正则性，最后选择密度误差和宿主阈值。一般测试族的删点引理安排整除条件，实际 regular-complex embedding 将副本送回最初的宿主。

最终得到：对每个 `0 < d ≤ 1`，存在 `η > 0` 和 `n₀`，使任意 `n ≥ n₀` 上的 `Dense S d η` 宿主都包含 `F`。这与原生密度为零的量词等价完全匹配。

`docs/AUXILIARY_PRODUCT_NEXT_20261209_ZH.md` 保留此前提出辅助宿主归纳时的历史审查；这些待证步骤现在已有实际定理。当前完成范围是主定理及本工程列出的辅助结果，没有声称已经逐条形式化论文的所有附带定量估计或所有应用。

形式化维护者：Xizhi Liu。代码与证明开发由 ChatGPT 辅助。

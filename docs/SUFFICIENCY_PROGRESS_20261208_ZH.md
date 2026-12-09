# 一般 S-uniform 零密度刻画：充分方向的形式化进展

论文：*Zero Turán density under general uniformity conditions*。

作者：Heng Li、Xizhi Liu。

日期：2026-12-08。

## 当前结论

主定理的必要方向

\[
\pi_{\mathcal S}(F)=0\ \Longrightarrow\ \mathrm{FL}_{\mathcal S}(F)
\]

已经完成，仍使用实际有限禁图自由宿主定义的原生 `density`。本轮继续处理反方向，没有改动左边的定义，也没有把抽象调色板性质当成零密度的定义。

本轮新增的数学证明分成十五个模块。已完成的主要环节是：连续分部情形的完整有序着色选择器、着色 partite Ramsey 引理、一般上闭头面族的实际影子几何、分层产品空间的曝光和条件独立，以及任意测试族下的真实输入圆柱计数。

**一般充分方向尚未完成，完整双向主定理仍未宣称为已证明。** `Targets.lean` 中的 `CharacterizationStatement` 继续只是准确的目标命题。下面分别说明本轮证明了什么，以及还差什么。

## 一、连续分部的选择器已完整证明

给定一张连续分部的有限图，其每条边有同一个面颜色模式。假设随机宿主的每条候选边出现概率至少为 \(\rho>0\)，边之间可以任意相关。现在已经证明：可以事先确定有限宿主及 \(\delta>0\)，使得每个这样的随机宿主都存在一个固定嵌入 \(\phi\)，同时满足：

- \(\phi\) 保持顶点次序和分部；
- \(\phi\) 保留每个真子面的颜色，包括单点面和不包含于任何原边的面；
- 同一份 \(\phi(F)\) 的全部边同时出现的概率至少为 \(\delta\)。

这里的嵌入可以依赖随机宿主的分布，但在抽取随机结果前已经固定。宿主大小和 \(\delta\) 则先于这个分布选定。

证明直接调用已经验证的密度 Hales–Jewett 定理。设边字母表有 \(a\) 个元素，选取其在密度 \(\rho/2\) 下的维数 \(m\)。逐词边际下界先给出

\[
\mathbb E|W|\ge\rho a^m,
\qquad
\Pr\bigl[|W|\ge (\rho/2)a^m\bigr]\ge\rho/2.
\]

稠密词集包含组合线，而组合线至多有 \((a+1)^m\) 条。因此其中一条固定线以至少

\[
\delta=\frac{\rho}{2(a+1)^m}>0
\]

的概率全部出现。其变量坐标给出实际顶点注入；第一个变量坐标保证字典序保持。面颜色通过“第一个偏离指定颜色的投影”或“第一个不塌缩的投影”明确构造，颜色保存由逐点恒等式证明。

对应模块为 `SelectorDHJ`、`ConsecutiveSelector`、`SelectorOrder`、`SelectorFaceColors`。主要结论是

```lean
GeneralUniformTuran.ConsecutiveSelector
  .exists_uniform_colored_ordered_partite_copy_bound
```

## 二、从概率选择器导出了着色 partite Ramsey 引理

`PartiteColoredRamsey` 已证明：对固定的有限边色集，先构造一个有限有序宿主；随后无论怎样给宿主边着色，都有一个保序、保面颜色的单色 partite 副本。

证明取一个均匀随机颜色，只保留这个颜色的边。每条边的保留概率恰为 \(1/|K|\)。上面的选择器给出一个固定副本以正概率全部保留，于是某个颜色包含其全部边。这一步没有假设另一个 Ramsey 定理。

主接口 `exists_colored_partite_ramsey` 保护所有 \(1\le q\le Q\) 阶面的颜色，其中 \(Q\) 可以大于图的一致度。这样，后续一般结构的 partite construction 不会被限制为只能保存候选边的真子面。相应的共同类型假设也在定理中明确给出。

这仍是 **partite Ramsey 引理**；一般有序面着色结构的有限拼接与迭代尚未证明。两者在工程和本文说明中保持区分。

## 三、一般头面族的独立性已接到原始面变量

`HeadShadowGeometry` 处理所有非空真子面，允许 heads 同时具有多个阶数。它证明：若 heads 在真子面中上闭，且一个 head 的颜色在共同模式的所有坐标中唯一，则同一个顶点处于不同位置的两组边，其整个 head shadows 不相交。

关键论证很直接。假设两条边共享 head face \(A\)，也共享顶点 \(v\)。若 \(v\in A\)，共同面的位置已经确定 \(v\) 的位置。否则把 \(v\) 添进 \(A\)：只要得到的面仍是真子面，上闭性使它仍为 head，因而仍确定 \(v\) 的位置。如果添入后成为整条边，则两条边相同。两种情况都排除了“共享 head 而顶点位置不同”。

现在的结论可直接用于一个多层图中的当前模式子族，不要求整个环境图的所有边同型。

`LayeringStages` 从 freshness 推出：当前 inputs 已经曝光，当前 heads 尚未曝光，较早模式的全部坐标都已曝光。`ProductExposure` 对每个实际面允许不同的有限空间和不同概率律，直接证明 old/future 产品分解。正概率的 old assignment 诱导支持中的局部 input assignment。

`LayeredProductModel` 进一步把这些结论接到 `faceArray F` 的实际变量：冻结 old 后，当前边的条件边缘恰等于只在其原始 head laws 上平均 kernel；较早边的完整输入向量不依赖 future。

最后，`LayeredHeadIndependence` 从原始 full-face kernel 和 old assignment 实际重构 head-block 函数，再证明两者逐点相等。其当前位置类版本已经自动调用影子不交结论，得到整个边指标向量的相互独立。调用者不需要另行假设 shadow disjointness、head-only rules 或 independence。

独立性对任何固定 old assignment 都成立。正概率支持条件仅用于调用局部 completion 下界，二者没有混淆。

## 四、概率组合允许自适应选择副本

`ProductExposure.prob_exists_continuation_ge_mul` 证明：旧阶段成功概率至少为 \(\alpha\)，在每个成功的正概率 old atom 上，选中的旧 witness 的续接概率至少为 \(\delta\)，则最终“存在成功 witness”的概率至少为 \(\alpha\delta\)。不同 old atoms 可以选择不同 witness。

`LayeredProductModel` 还证明旧前缀事件只由 old coordinates 决定，以及固定图上前缀成功概率的对应递推。

这里必须保留一个实质区别：递推所需的是**当前阶段整份要求联合成功**的概率下界。逐边边缘至少为 \(\rho\) 本身不能提供它。较大宿主的构造和副本选择仍须由一般 head selector 完成，随后还要验证保色嵌入的拉回与复合。因此本轮没有把固定图的前缀递推称为完整的 product-embedding theorem。

## 五、原生密度到补全概率的计数已推进到实际圆柱

`InputCylinder` 明确构造原始 \(\mathcal S\) 上的测试关系：对 \(T\in\mathcal S\)，检查所有包含在 \(T\) 中的输入面条件。得到的 `TestSystem.domain` 恰好是所有 input-face 条件同时成立的实际注入元组。没有给原测试族额外添加单点测试，也没有约束其未覆盖的位置。

`RegularityCompletion` 进一步把元组拆成已覆盖位置和自由位置。记

\[
c=\left|\bigcup\mathcal S\right|,\qquad q=r-c,
\]

并令 \(M_{\rm in}\) 是满足固定输入关系的 covered assignments 数。若有 \(t\) 个等大簇，每簇 \(M\) 个顶点，已覆盖位置占据互异的指定簇，则已证明精确计数

\[
|\mathrm{raw}|=M_{\rm in}(tM-c)_q,
\qquad
|\mathrm{crossing}|=M_{\rm in}(t-c)_qM^q.
\]

其中 \((x)_q\) 为下降阶乘。这是实际有限元组之间的双射给出的计数，没有遗漏阶乘；\(c=0\) 和 \(q=0\) 也包括在内。代码随后证明

\[
|\mathrm{crossing}|\ge
\left(1-\frac{r^2}{t}\right)|\mathrm{raw}|.
\]

`HostCompletionRepair` 将 native `Dense S d η H` 作用于这个输入圆柱，在规定误差预算下得到 crossing 边数至少为其大小的 \(7d/8\)。再由近等大的实际 cells，把按顶点数加权的平均密度转成均匀 cell 平均密度至少 \(3d/4\)，最终得到

\[
\Pr_{\text{uniform cell}}\left[d_{\mathrm{cell}}\ge d/2\right]\ge d/4.
\]

`good_completion_probability_from_counted_cylinder` 已把原生密度、真实圆柱计数和这个概率估计接起来。它仍明确需要实际地址 cells 的不交分割、近等大估计和一个全局大小下界；这些必须从现有正则地址系统构造出来，不能当成完整宿主定理已经完成。

坏地址的加权质量转成均匀概率的 \(2\sigma\) 界，以及先排除所有全局坏事件、再取一个成功的自适应 witness，也已证明。碰撞控制使用足够的 \(N^2/t\) 上界，不声称复现稿件更精细的 \(\binom N2/t\) 常数。

## 六、未覆盖位置的顶点删除误差已显式证明

把测试关系延拓到大图时，未被任何测试覆盖的位置仍可能取到将被删除的顶点。因此一般测试族不能无条件使用“测试元组恰好对应”的旧限制引理。

`DensityRestriction` 直接数这些额外元组。由 \(N\) 个顶点限制到 \(M\) 个顶点，额外损失至多

\[
N^r-M^r\le r(N-M)N^{r-1}.
\]

因此，只要

\[
\eta N^r+(N^r-M^r)\le\eta' M^r,
\]

原图的 \((d,\eta,\mathcal S)\)-稠密性就传到诱导子图的 \((d,\eta',\mathcal S)\)-稠密性。代码另证：若测试确实覆盖全部位置，就可以去掉额外删除项。

## 七、剩余工作

下一段实质证明是一般有序面着色结构的有限 Ramsey 构造。已证明的任意面阶数 partite Ramsey 引理提供局部组件，接下来仍要完成有限拼接与迭代，随后处理区间复制、交错位置的顺序修复、多族同时选择，以及有限联合律的近似齐次化。

得到一般 head selector 后，需要在辅助宿主上做真正的结构归纳，把已经证明的曝光、条件边缘、独立性和自适应概率组合用于实际保色嵌入，并验证嵌入复合保留旧要求。

宿主一侧还需为任意输入下闭包建立正则地址的 completion cells，将它们与独立面标签实验精确对应；再落实参数次序，调用已经验证的强正则性、地址计数和实际宿主嵌入。该路线当前不需要新增 `SingletonTransfer` 依赖。

这些仍是实质工作，不能把本轮的局部引理视作完整主定理的替代。

## 验证记录

本轮保留 Lean 4.36.0 和此前固定的全部依赖提交。十五个数学模块均已单独构建，独立展开的检查明确记录概率量词、实际面变量、原生密度和自适应 witness 的陈述。最终完整验收已经通过，结果记录于 `verification/verification.json`。

| 验收项目 | 结果 |
| --- | --- |
| 完整工程构建 | 通过，Lake 报告 7,194 个构建任务 |
| 本地 Lean 文件 | 84 个，15,930 行；其中数学模块 72 个、检查模块 12 个，均包含各自根模块 |
| 本轮新增数学模块 | 15 个 |
| 占位证明检查 | 通过，无 `sorry`、`admit` 或自定义数学公理 |
| 本地构建 warning | 0 |
| 独立展开的数学陈述 | 全部通过 |
| 按来源追踪的传递公理审查 | 5,396 项声明通过，包含私有声明 |
| 允许的公理 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 依赖提交与兼容补丁 | 验收前后一致 |
| 源码冻结 | 94 个文件在验收前后完全一致 |

公理审查的来源计数为：本工程 `GeneralUniformTuran` 1,869 项、`UniformTuran` 3,324 项、`DensityHalesJewett` 185 项、`ShelahHalesJewett` 18 项。这里统计的是声明，不是独立数学定理的数量。

冻结源码快照的 SHA-256 为：

```text
aa80815a6111e03354ac0ed3e55ef7499434db43b558dad26419a19e6a9a16ae
```

上传的 Stage 10 原工程保持原状；当前工程仍原样复用其中的二十一个模块。没有声称重新验收原包的全部 984 个文件。

完整验收命令为：

```bash
python3 scripts/verify.py
```

该验收会检查无占位证明、模块全部可达、依赖提交及兼容补丁、完整构建、独立数学陈述、按模块来源追踪的全部传递公理，以及验收前后源码快照一致。允许的逻辑公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

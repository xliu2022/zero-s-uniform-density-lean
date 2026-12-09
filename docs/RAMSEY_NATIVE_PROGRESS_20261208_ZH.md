# 形式化进展：一般着色 Ramsey、联合律与原生正则地址

论文：*Zero Turán density under general uniformity conditions*  
作者：Heng Li、Xizhi Liu  
日期：2026 年 12 月 8 日

## 当前结论

一般主定理的必要方向已经完成：

\[
\neg\mathrm{FL}_{\mathcal S}(F)\Longrightarrow\pi_{\mathcal S}(F)>0,
\qquad
\pi_{\mathcal S}(F)=0\Longrightarrow\mathrm{FL}_{\mathcal S}(F).
\]

一般充分方向仍未完成。`Targets.CharacterizationStatement` 仍是目标定义，不能把它的编译通过解释为充要条件已证明。

本检查点完成了此前留下的两个实质环节：一般有序面着色 Ramsey 及完整联合律近似齐次化；任意输入下闭包对应的原生正则地址、独立面变量及不规则地址清理。此前只能在连续分部里做的 Ramsey 构造，现已提升为一般结构上的无条件定理。此前以 cell partition 和 counting hypotheses 为参数的概率估计，现已实际应用于原生 `LabelSystem` 的单元。

## 1. 一般有序面着色 Ramsey 已完成

### 实际证明的陈述

固定最大面阶数 `Q`、有序面着色结构 `A,B` 和有限非空副本颜色集 `K`，存在有限有序面着色结构 `C`，使得任意对 `C` 中 `A` 副本的 `K` 着色，都有一个 `B` 副本，其中全部 `A` 副本同色。

Lean 入口为：

```lean
GeneralUniformTuran.ColoredRamsey.exists_colored_ramsey
GeneralUniformTuran.ColoredRamsey.exists_embedding_colored_ramsey
GeneralUniformTuran.ColoredRamsey.exists_finitely_colored_ramsey
```

第二个陈述直接对实际保序、保面颜色的嵌入着色。第一个采用顶点集合着色，两者之间的转换也有证明：一个有限有序副本由其顶点像唯一决定。因此没有把“副本着色可以扩充到集合着色”留作额外假设。

这里的嵌入是实际 `OrderEmbedding`，并对每个 `1≤q≤Q`、每个实际 `q` 元面保持颜色。`Q` 可以大于源结构的顶点数。空源、空目标和没有副本的投影都被包含。结构本身的各阶颜色集不需要有限；需要有限的是额外的副本颜色集。

### 证明怎样接起来

初始结构在每个目标大小的分部列表上种一个私有目标副本。随后逐个处理源大小的分部列表。在一个指定列表上，把全部源副本作为字母表，应用此前已证明的有色 partite Ramsey 引理，扩大这一部分的公共核心；再沿所有可行的保序、保色、保分部核心嵌入，贴上整份旧结构。

不同附件只会在公共核心重叠。重叠面的颜色一致性已实际证明，剩下的面赋默认颜色。每一步得到的都是有限结构和真正的嵌入。

有限迭代使源副本的额外颜色只取决于它占据哪些分部。最后用普通有限 Ramsey 定理选分部，在初始种下的目标副本中得到所需结论。

`ColoredRamseyIteration` 中的一步扩张性质是一个明确的中间命题；`ColoredCanonicalStep.hasCanonicalExtensions` 已从实际 partite 构造证明它。最终定理不接受这个性质作为输入。

## 2. 联合分布的近似齐次化已完成

入口：

```lean
GeneralUniformTuran.ColoredLaw.exists_colored_law_canonization
```

给定目标结构 `A`、观察顶点数上界 `K` 和 `ε>0`，先选宿主 `B`。对 `B` 上任意随机超图分布，都能选出一个保序、保色的 `A` 副本，使任意两个至多 `K` 个顶点、面着色类型相同的子结构满足：

\[
d_{\mathrm{TV}}(\mu_1,\mu_2)\leq\varepsilon,
\qquad
|\mathbb E_{\mu_1}f-\mathbb E_{\mu_2}f|\leq\varepsilon
\quad(0\leq f\leq1).
\]

这里比较的是完整配置分布，包含对非边的规定。它足以控制克隆比较中用到的各种联合事件和矩，而不只是单条边的边缘概率。

证明复用了旧工程中已经证明的 `FinLaw.meshColor` 和同网格单元的概率误差估计，新增部分把网格颜色接到一般有序着色 Ramsey。只需枚举目标 `A` 中实际出现的有限多个诱导类型，因而不需要枚举一个无限结构颜色集上的所有可能类型。

量词顺序为：先选宿主，再给概率分布，再选副本，最后采样。结论使用原分布的 `restrict`。没有对一个成功事件条件化，也没有平均不同的分布来换取对称性。

## 3. 原生地址与实际输入条件已经对上

地址的 singleton 部分指定顶点所属的簇；至少二阶的面携带原生数值标签。`PositionAddresses` 将位置面、簇面和原生 `Address` 通过实际双射连接起来。

对于任意测试族 `S`，输入分两部分：被测试覆盖的位置固定簇号，属于实际输入下闭包的数值面固定标签。没有被测试覆盖的位置保持自由。

`AddressInputCells.cells_cover` 和 `cells_disjoint` 证明：所有合法原生 full-address cells 两两不交，其并集恰好是这个输入条件下的 crossing cylinder。这是由 `P.addressClass` 和真实有序元组构造出来的分割，不是一个要求外部填入的分割证书。

原生计数定理给出每个 cell 的共同中心及 `1±μ` 大小界，并给整个 cylinder 的全宿主尺度正下界。按原位置枚举簇像，不会擅自将簇号重新排序，也不会额外引入一个阶乘因子。

## 4. `d/4` 已经成为原始面变量上的核下界

主要入口：

```lean
GeneralUniformTuran.AddressSamplingBridge.native_good_completion_lower
GeneralUniformTuran.AddressSamplingBridge.native_kernel_lower
GeneralUniformTuran.AddressFaceProduct.current_native_edge_lower_permuted
```

从原生 `Dense S d η H` 出发，真实 cell 分割和计数给出：固定输入后，均匀补全中，宿主相对密度至少 `d/2` 的 cell 比例至少为 `d/4`。所用条件包括

\[
\frac{r^2}{t}\leq\frac d{32},\qquad
\eta\leq\frac{d\,c_T}{16},\qquad
0\leq\mu\leq\frac1{100},
\]

其中 `c_T` 是原生地址计数给出的正比例常数；另外保留真实低层正则性、计数容差、标签正性和参数上界。

随后通过实际双射证明：独立抽取剩余簇号及面标签，再要求簇号不重复，正好对应均匀合法地址补全。证明给的是精确概率乘法恒等式，不是把“分布相同”列作假设。碰撞时局部核定义为真；已经碰撞的输入也单独覆盖。

`FaceCoordinateSplit` 把这个分块采样改写成真正的 `ProperCoordinate` 乘积，`AddressFaceProduct` 又把它放回 `LayeredProductModel` 的实际面变量中。因此最终得到的是冻结旧变量后，当前层一条实际边的核概率至少为 `d/4`。

分层允许输入面集合经过位置置换。相应 wrapper 已使用原生密度的置换不变性处理这一点，输入仍是原始 `Dense S d η H`，不增加额外测试。

## 5. 不规则地址清理使用同一个实际全局实验

`NativeAddressAvoidance` 从原生 `StrongRegularity.irregularTopCarrier` 的体积上界证明：均匀地址为不规则地址的概率至多 `2σ`。把无序的簇集合改写成有序簇嵌入时，每个簇集合的 `r!` 重数已严格计数，并在分子、分母中同时处理。

全局实验为每个候选顶点独立选簇号、为每个实际面独立选数值标签。任意一条固定候选边的局部边际与原生地址实验相同。对全部候选边一次性清理，在

\[
\frac{N^2}{t}+\binom Nr\,2\sigma<\alpha
\]

时，可以从成功概率至少 `α` 的自适应存在事件中，选到一个簇号全局互异、所有候选顶阶地址都规则、且仍然成功的结果。这里成功见证可以随随机结果而变。

`GlobalFaceProduct` 已证明这个全局实验与真正的 `ActualFace` 独立乘积完全一致，并证明每条边读取的是同一组共享实际面变量。不是只核对单边边缘分布后就把两个整体实验当成相同。

此外，`AddressCellDensity` 证明乘积载体 `K×W` 上用来定义 good cell 的密度，与原生 sigma 载体上的 `addressHostDensity`、top-polyad density 严格相等。无需另加一个“这两个密度相同”的前提。

`NativeSelectedEmbedding` 已补出下一段运输：把选中的全局地址扩成同一个真实宿主地址，逐面证明其限制与各条选中边的局部地址相等；再由每条边的 good 和 regular 条件现场构造 retained configuration 中的副本，调用已验证的原生嵌入定理得到原宿主中的真正副本。计数及嵌入的数值容差明确保留，没有把“存在 retained-copy”作为额外证书。

本轮还把清理和提升真正合在一起，入口是

```lean
GeneralUniformTuran.NativeSelectedEmbedding.containsCopy_of_positive_product_selection
GeneralUniformTuran.NativeSelectedEmbedding.containsCopy_original_of_positive_product_selection
```

它们接受原始 actual-face 乘积中“存在一个使 `F` 所有边核成功的候选注入”的概率至少 `α`，在上述坏事件预算及原生正则嵌入参数下，直接推出实际宿主含有 `F`。概率下界本身仍明确保留为前提，等待一般 product embedding 提供；该前提尚未从 `FaceLayered` 自动推出。

## 6. 仍未完成的部分

最大的剩余工作在一般选择器和辅助宿主归纳。

1. 一般位置一致图的概率选择器还需把区间复制、顺序修复、孤立顶点恢复和多族同时选择组合起来。`IntervalReplication` 已实际构造 `N` 重有序区间，并证明任意两块的限制就是指定的两块结构；`IntervalOverlap` 已证明无独立性正交叠估计。二者仍须与共同扩张及 Ramsey 选择组装成完整的区间复制分布性质。一般 Ramsey 本身已不再欠缺。
2. 一般 head selector 还需把实际克隆结构、同型配置、整行独立性和已经证明的近似逆拆分估计接成完整归纳。
3. Product embedding 必须在任意辅助目标 `J` 上构造 `K_i(J)=K_{i-1}(A_i(J))`，并实际复合由旧变量选出的副本与当前层选择出的嵌入。现有固定图的前缀引理不能替代这一点。
4. 最后还需完成参数选择的量词顺序，调用强正则分割和实际宿主嵌入，得到一般充分方向并与必要方向合并。

单边 `d/4` 下界并不自动给出整个目标图同时出现的正概率。不同边可能相关；选择器、分层曝光与辅助宿主归纳正是为了解决这一问题。因此本版没有把这些单边结果直接包装成一般主定理。

## 7. 复用范围和审查口径

用户上传的 127 页综述工程保持原状。当前项目继续保留 21 个逐字复制模块，共 4,997 行，并在当前 Lean 版本重新编译；没有声称重新验收上传原工程的全部 984 个模块。

一般 Ramsey 使用已证明的 partite/DHJ 构造和普通有限 Ramsey；联合律比较复用原有概率网格；正则地址部分复用原生低层正则性、计数、carrier 和嵌入结论。依赖版本和两处工具链兼容补丁不变。

独立陈述检查展开了保序映射、各阶面颜色保存、原生输入圆柱、真实概率 law 和清理结论，核对是否遗漏了条件或加入了结果本身作为前提。传递公理审查覆盖按源码模块来源识别的声明，包含 private declarations，只允许 `propext`、`Classical.choice`、`Quot.sound`。具体本次验收记录见工程内 `verification/verification.json`。

## 8. 本次统一验收结果

执行 `python3 scripts/verify.py`，结果为 **passed**。

| 项目 | 结果 |
| --- | ---: |
| 工具链 | Lean 4.36.0 |
| 本轮新增 Lean 模块 | 30 |
| 新模块行数 | 5,839 |
| 当前全部 Lean 文件 | 114 |
| 当前全部 Lean 行数 | 21,799 |
| 数学模块，包含根模块 | 97 |
| 检查模块，包含根模块 | 17 |
| 完整构建 | 7,254 jobs，通过 |
| 本地数学及检查 warning | 0 |
| 按模块来源审查的声明，含依赖及 private declarations | 6,060 |
| 本工程 `GeneralUniformTuran` 声明 | 2,533 |
| `UniformTuran` 依赖声明 | 3,324 |
| `DensityHalesJewett` 依赖声明 | 185 |
| `ShelahHalesJewett` 依赖声明 | 18 |
| 源码占位证明扫描 | 通过 |
| 验收前后源码、配置和脚本冻结核对 | 124 个文件完全相同 |

本轮相对于上一检查点没有修改已有数学模块的证明；已有 Lean 文件中，只更新了两个根模块的 imports。新增模块中的定理通过实际调用此前的结果接入工程。

冻结快照 SHA-256：

```text
d718a0459d28390478f1ee42a7c6da2e32cd068108b46addef78086714595385
```

允许的传递基础公理仅为：

```text
propext
Classical.choice
Quot.sound
```

上述数字统计工程及依赖的声明，不表示新增了 6,060 个定理，也不表示一般主定理已经完成。完整构建日志、逐个检查日志、公理审查日志和冻结前后逐文件 SHA-256 均随代码包提供。

# 下一步：辅助着色宿主上的分层乘积嵌入

日期：2026-12-09。本文记录完成一般 head selector 之后的接口审查和后续证明路线。**本文件中的新主陈述尚未形式化，不是已证明定理；工程没有为它加入 `axiom`、占位证明或结论证书。**

## 1. 下一条定理必须量化任意辅助目标

令 `J` 是任意有限有序面着色结构，`before` 是完整 fresh sequence 的一个前缀。所需定理应先构造一个更大的着色宿主 `K` 和正数 `α`，然后对 `K` 上任意有限实际面字母表、各坐标概率分布及真实 full-face kernels 成立。

概率前提只允许是：每个前缀模式的每条匹配边，在每个有正质量的 input assignment 上，补全 head variables 后的 kernel 成功概率至少为给定 `ρ > 0`。

结论是原始实际面乘积空间中

\[
\alpha\leq\Pr\bigl(\exists f:J\hookrightarrow K,
\quad J\text{ 中前缀全部匹配模式边经 }f\text{ 后成功}\bigr).
\]

这里 `f` 可以依赖完整随机样本。后续旧变量曝光时，需要将旧前缀成功事件证明为只依赖 old，从而选择仅依赖 old 的辅助副本。该性质来自曝光定理，不是额外独立性前提。

尤其要注意，前缀要求必须覆盖 **J 中全部匹配边**，不能只覆盖最初目标图 F 中的边。归纳时旧层的目标将是新建的 head-selector 宿主，它有原 F 中不存在的顶点和边。

## 2. 建议的实际定义

可先定义完整候选图：

```lean
allEdges r N := UHypergraph.fromPattern Finset.univ
```

每个 `e : RSubset r N` 对应 `allEdges r N` 中同一实际边，记为 `fullEdge e`。由模式 `s : PatternStage (ProperCoordinate r) L` 构造 `stageBase s`，以适配已证明的 `HeadIndependentLaw.Matches`。

若 `kernel` 是 K 的完整候选图上的实际 full-face kernel，前缀副本成功应定义为：

```lean
∀ s ∈ before, ∀ e : RSubset r J.size,
  HeadIndependentLaw.Matches J.color (stageBase s) e →
    LayeredProductModel.edgeEvent
      (allEdges r K.size) kernel
      (fullEdge (RSubset.map f.toEmbedding e)) x
```

用 `prefixOccurs J K before kernel f x` 表示这个命题。这只是实际事件的定义，不携带任何概率、补全或嵌入结论。

主定理的量词次序应保持：

```text
fresh stages, prefix, J, ρ
  → ∃ K, ∃ α > 0
  → ∀ Cell, ∀ μ, ∀ kernel
  → 每条匹配边在支持输入上的真实补全概率下界
  → α ≤ Pr_μ(∃ f, prefixOccurs ... f)
```

`K`、`α` 必须先于实际面字母表、各坐标 law 和 kernels。这样它们才能在最终正则参数和全局碰撞预算之前固定。

## 3. FL 标签到完整面着色

当前 head selector 不要求 `Fintype (Colors q)`，所以不需要先压缩所有标签到有限集合。

对一般标签类型 L，可以取每阶颜色类型 `Option L`。实际非空真面 U 的颜色是 `some (w.labeling.label U)`，其他面使用 `none`。`stageBase s` 在相应真坐标面上取 `some (s.pattern A)`，其他位置取 `none`。FL 的实际标签类型为 `Fin r × ℕ`。

需要证明以下直接接口：

- 原图每条边的着色模式由 `w.covers` 给出，且满足 `Matches`。
- 当前 head 的 typed coordinate label 相等，推出原 stage 标签相等。
- 当前 head 标签在全部坐标中唯一，由 `FreshSequence.shared_head` 和 `head_avoids_own_input` 得到。
- `s.input ∈ permutedInputMasks S` 推出 heads `Finset.univ \ s.input` 向上封闭。

这些性质也要用于任意辅助 K 中的全部模式匹配边，而不是把原 F 的 `Layering` 直接套到 K 上。

## 4. 任意辅助宿主上的实际曝光

从 K 的面颜色读出 `Option L` 标签。`none` 可以视为已曝光；`some l` 是否已曝光由

```lean
l ∈ LayeringExposure.oldLabels stages before
```

决定。

对当前模式的任意匹配边，`FreshSequence` 的曝光结论应给出：

```lean
A ∈ s.input ↔ orderedFace ... e A ∈ exposed
```

对早层匹配边，其全部实际面都已曝光。因此早层整份前缀副本成功，包括“存在某个 colored embedding”的事件，都只依赖 old。

已有 `LayeredProductModel` 和 `LayeredHeadIndependence` 的结论以一个实际 `Layering w` 为接口。辅助 K 未必方便携带满足 `covers` 与 `occurs` 的此类 w。这里需要将相应重构推广为对任意实际 old 面集合和上述 input/exposed 等价成立的引理，不能把辅助 K 的分层结构直接假定出来。

## 5. 冻结后的真实 head law

在整个 K 上先构造当前层配置。固定一个 old assignment 后：

```text
当前完整模式匹配边：读取原始 kernel(assemble old future)
其他边：恒为 true
```

再把原始 `futureLaw μ exposed` 沿该配置映射推前，得到 `νold`。

最紧的独立性桥可作如下通用陈述。给定真实允许图 F、实际面集合 S、坐标输入集 I、full-face kernels 和 old，假设

```lean
∀ e : EdgeAlphabet F, ∀ A : ProperCoordinate r,
  A ∈ I ↔ orderedFace F e A ∈ S
```

则以上真实冻结配置的 law 满足

```lean
HeadIndependentOn F (Finset.univ \ I) νold
```

证明可复用现有 `frozenFamilyValues` 与 `independent_pi_disjoint_functions` 的构造：不同 head shadows 对应不交的实际 future 坐标块，整份 kernel 指示向量是这些块的确定性函数。无需补全概率或正性假设。

边际下界另由 `prob_frozen_kernel_eq`、`frozen_input_weight_pos` 和真实支持输入补全条件推出。非匹配边恒真，只需 `ρ ≤ 1`。

旧变量选出的 `f : A → K` 在每个 old fiber 内是固定的。先在 K 上证明法则性质，再调用已经证明的

```lean
HeadIndependentLaw.HeadIndependent.restrict
Selector.EdgeMarginals.restrict
```

即可沿 f 限制，不必另为自适应 f 建立一套新的产品分布拉回。全过程不对任意成功事件重新条件化。

## 6. 非循环的归纳步骤

设已经处理 `before`，下一模式是 s，当前辅助目标是 J。

1. 在 J 上取当前模式的真实图 `matchingGraph J.color (stageBase s)`。由 freshness 和本轮已证明的 `HeadSelector.exists_copy_bound`，得到宿主 A 与正下界 δ。
2. 对辅助目标 **A** 调用旧前缀的归纳假设，得到 K 和 α。即实际递归为 `K_(before+s)(J) = K_before(A_s(J))`。
3. 在 K 上曝光旧实际面变量。旧成功事件提供 `f : A → K`，并保证 A 中全部早层匹配边经 f 成功；f 只按 old 选择。
4. 在当前 old fiber 的 `νold.restrict f` 上应用 head selector，得到 `g : J → A`，其当前模式的整份边事件概率至少 δ。
5. 对 J 中任意早层匹配边，`HeadIndependentLaw.Matches.map` 保证它经 g 后仍是 A 中同一模式的匹配边。因此 f 的旧成功保证传给复合嵌入 `g.trans f`。
6. 使用 `ProductExposure.prob_exists_continuation_ge_mul`，把旧成功下界 α 和当前 continuation 下界 δ 组合成 αδ，再用事件包含得到新前缀的自适应副本下界。

这一归纳只调用已经完成的 head selector、旧前缀的归纳假设和真实产品曝光，不循环调用产品嵌入目标。

## 7. 与已有原生地址定理的接合

完整前缀 `before = stages`、辅助目标取 FL 给出的源着色结构后，`w.covers` 将前缀全匹配要求应用到 F 的每一条真实边。

已有接口的用途是：

- `AddressFaceProduct.current_native_edge_lower_permuted`：提供实际面变量上的允许置换输入补全下界，最终取 `ρ = d/4`；
- `GlobalFaceProduct`：保证产品选择与地址清理使用同一组共享实际面变量；
- `NativeSelectedEmbedding.containsCopy_original_of_positive_product_selection`：在全局碰撞及不规则预算小于所得 α 时，给出原生宿主中的真实普通副本。

这些桥已经存在，但将它们对任意辅助候选图实例化、整理所有参数依赖顺序并完成密度零结论，仍需实际证明。不能把已知单边下界或固定 F 上的前缀递推直接称为完整辅助宿主产品定理。

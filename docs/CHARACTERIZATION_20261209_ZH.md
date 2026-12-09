# 一般 S-uniform 零密度主定理：完整形式化

论文：**Zero Turán density under general uniformity conditions**  
作者：**Heng Li、Xizhi Liu**  
检查点日期：**2026 年 12 月 9 日**  
状态：**主定理的两个方向、原生密度接口和最终充要条件均已证明，统一验收通过。**

## 1. 已经证明了什么

对一致度 \(r\ge 2\)、由真坐标子集组成的测试族 \(\mathcal S\)，以及至少有一条边的有限 \(r\)-一致超图 \(F\)，已经完成

\[
\pi_{\mathcal S}(F)=0
\quad\Longleftrightarrow\quad
\mathrm{FL}_{\mathcal S}(F).
\]

左边使用上传的 Stage 10 工程中原有的 `GeneralUniformTuran.density`。它是对实际有限禁图自由宿主定义的密度上确界。右边使用本工程原来的 `FaceLayered` 定义：允许选择顶点次序；标签赋给实际共享面；按完整边模式分层；新头标签满足 freshness 条件。

最终入口在 `GeneralUniformTuran/Characterization.lean`：

```lean
theorem characterization : CharacterizationStatement
```

这里已经构造了目标命题的证明。原目标仍单独保存在 `Targets.lean`，它的定义没有被替换。

底层定理为：

```lean
theorem density_zero_iff_faceLayered {r n : ℕ} (hr : 2 ≤ r)
    (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hF : F.edges.Nonempty) :
    density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ↔ FaceLayered S F
```

这一底层等价实际上不需要 `ProperTests S`；主入口保留论文原目标中的该假设。原先独立定义的 `singleSTuranDensity` 也有相同等价，并由 `localCharacterization` 证明原来的本地目标。

## 2. 本轮补齐的核心步骤

上一检查点已经完成必要方向和一般 head selector。本轮补齐了完整辅助宿主归纳，并将它接到实际正则宿主。

| 环节 | 本轮完成的实际结论 | 主要模块或定理 |
| --- | --- | --- |
| 辅助结构中的曝光 | freshness 决定哪些实际面已被曝光；旧事件只读取这些面 | `AuxiliaryPatterns`、`AuxiliaryExposure`、`AuxiliaryPrefix` |
| 固定旧变量后的选择 | 实际冻结律满足 head 独立性；输入条件补全推出单边概率 | `FrozenHeadLaw`、`AuxiliaryStageSelection` |
| 全部匹配边的归纳 | 任意辅助目标的所有已处理模式边同时成功，统一正下界先于模型选定 | `exists_auxiliary_product_bound` |
| 原图的乘积嵌入 | FaceLayered 推出普通注入副本，所有边在同一个实际面样本中成功 | `exists_faceLayered_product_bound` |
| 原生地址连接 | 原生密度推出全部允许 mask 的补全，再推出整副本成功概率 | `native_allSupportedCompletions`、`exists_native_product_selection` |
| 正则性和参数 | 选择容差、安排整除尺寸、调用实际强正则性并控制清理损失 | `NativeSufficiencyParameters` |
| 一般充分方向 | 任意足够大的原生稠密宿主都包含 \(F\) | `NativeSufficiency.faceLayered_forces` |
| 完整主定理 | 两个方向合并为原目标的证明 | `density_zero_iff_faceLayered`、`characterization` |

### 2.1 为什么辅助宿主归纳能够保留旧层

只要求原图中几条已经选好的边成功，不足以支撑下一层选择。下一层可能需要换一个子副本，原来的成功条件必须在换副本后仍然有效。

这里的归纳命题同时控制辅助目标中**所有匹配已处理模式的边**。处理新层时，先构造该层 selector 所需的目标 \(A\)，再对 \(A\) 应用旧前缀的归纳结论。在原始面变量空间中固定旧变量后，当前层的 selector 选择 \(J\hookrightarrow A\)。将它与旧嵌入复合，旧模式边的成功性随保色嵌入一起保留。

归纳在任意辅助目标 \(J\) 上进行，因此实际实现了之前提出的宿主递推

\[
K_i(J)=K_{i-1}(A_i(J)).
\]

单层的条件概率下界与旧前缀的概率下界通过实际乘积空间积分相乘。证明没有在“此前成功”这个任意事件上直接断言剩余变量独立；它先固定全部旧面变量，再在每个有正质量的旧纤维内应用 head selector。

### 2.2 最终乘积定理的量词

对给定 \(F,\mathcal S\) 和正补全下界 \(\rho\le1\)，先选择

\[
N\in\mathbb N,\qquad \alpha>0.
\]

随后才任取每个实际面的有限状态空间、各面的独立分布及每条候选边的局部 kernel。只要每个允许输入 mask 在每个有正质量的输入下都有至少 \(\rho\) 的补全概率，就有

\[
\Pr\bigl[
\exists f:V(F)\hookrightarrow[N],\ 
\text{所有 }f(e),\ e\in E(F),\text{ 同时成功}
\bigr]\ge\alpha.
\]

这里每条边读取的是同一个按 `ActualFace` 索引的样本。两条边共享一个实际面，就读取同一个随机变量。源图的完整顶点集保留，包含孤立点。

最终 \(f\) 是普通注入，可以不保序。kernel 始终按目标像边的递增次序读取变量，所以换源图顶点次序只改变同一实际像边的描述，不要求额外的 kernel 置换不变性。

### 2.3 原生选择和清理使用同一个样本

原生地址模型提供 \(d/4\) 的单边补全下界。`native_allSupportedCompletions` 将它落实到每个允许 mask 和每条实际候选边，`exists_native_product_selection` 再调用完整乘积定理。

由此得到的副本可以随样本改变。清理同时覆盖候选顶点集上的全部候选边，使副本的这种依赖不会破坏概率估计。成功概率的正下界来自已经证明的乘积定理；它没有留在最终充分方向的假设中。

## 3. 参数选择没有循环

充分方向实际采用以下顺序：

\[
(\mathcal S,F,r,d)
\longrightarrow (N,\alpha)
\longrightarrow (\sigma,s)
\longrightarrow (\varepsilon(t,a),R(t,a))
\longrightarrow (T,k)
\longrightarrow (\eta',D)
\longrightarrow (\eta,n_0)
\longrightarrow (n,H).
\]

先由原生乘积选择取得 \(N,\alpha>0\)，再选择

\[
\sigma=\min\left{
\operatorname{embeddingSigma}(|V(F)|,r,d/2),
\frac{\alpha}{8\left(\binom Nr+1\right)}
\right\}.
\]

初始簇数 \(s\) 足够大，使随后每个 \(t\ge s\) 都满足

\[
\frac{r^2}{t}\le\frac d{32},
\qquad
\frac{N^2}{t}+2\sigma\binom Nr<\alpha.
\]

第一个条件用于单边补全；第二个条件保证候选簇碰撞和不规则地址的总损失小于整副本的成功概率。

下层容差取实际 embedding、全局地址计数、局部地址计数三个容差的最小值。它允许依赖随后输出的 \(t,a\)，因为强正则性定理接收的是预先指定的整个函数 \(\varepsilon(t,a)\)。测试数也预先指定为实际 embedding 所需的函数。

`StrongRegularity.partitionExistence` 输出分划上界 \(T\) 后，才选择

\[
\eta'=\frac{d\,\operatorname{fraction}(T,r,r-1)}{16}.
\]

因此密度误差可以依赖正则划分的最终上界，同时不会反过来改变 \(N,\alpha\)。

## 4. 整除删点对一般测试族成立

使用的强正则性接口要求宿主阶数被 \(D=sT!\) 整除。证明从原宿主删去少于 \(D\) 个顶点，保留

\[
m=D\left\lfloor\frac nD\right\rfloor.
\]

对一般测试族，必须计入离开保留顶点集合的元组；测试族未覆盖某些位置时也不能略掉这项。这里使用已经证明的一般删点误差

\[
\eta n^r+r(n-m)n^{r-1}.
\]

取

\[
\eta=\frac{\eta'}{2\cdot2^r},
\]

并预先增大 \(n_0\)，保证 \(n\le2m\)、\(m\ge k\) 和 \(rD\le\eta n\)，便有

\[
\eta n^r+r(n-m)n^{r-1}
\le2\eta n^r
\le\eta'm^r.
\]

这一步没有坐标覆盖假设。实际正则划分随后通过一个顶点等价描述保留宿主。得到 regular-complex embedding 后，副本先回到保留的诱导子图，再沿保留顶点的注入回到最初的 \(H\)。最终结论中的 `ContainsCopy F H` 是普通的保边注入。

## 5. 完整充分方向的精确陈述

```lean
theorem faceLayered_forces {r u : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin u)) (hr : 2 ≤ r)
    (hEdges : F.edges.Nonempty) (hF : FaceLayered S F)
    (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ H : UHypergraph r (Fin n),
        Dense S d η H → ContainsCopy F H
```

`η` 和 `n₀` 先于任意宿主选择。假设中没有强正则分划、成功概率、补全证书或预先存在的副本。

这个 forcing 结论通过已证明的 `SurveyDensityBridge.density_singleton_eq_zero_iff_forces` 转成原生密度为零。必要方向则沿用已经完成的实际随机调色板实现。两者在 `Characterization.lean` 中合并。

## 6. 统一验收结果

执行命令：

```bash
python3 scripts/verify.py
```

结果为 `passed`。完整记录、逐项日志及冻结清单在 `verification/` 中。

| 检查项 | 结果 |
| --- | --- |
| Lean 版本 | 4.36.0 |
| Lean commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lean 源文件 | 173 个，共 29,283 行 |
| 数学模块 / 检查模块，均含根入口 | 148 / 25 |
| 完整构建 | 7,372 jobs，成功 |
| 本地数学与检查模块 warning | 0 |
| 独立检查与构建命令 | 26 条，退出码全部为 0 |
| 本地占位证明及额外公理声明扫描 | 通过 |
| 传递公理审计，包含 private declarations | 6,622 个声明，全部通过 |
| 源码、配置、脚本与补丁冻结 | 183 个文件，验收前后完全一致 |
| 固定依赖 | 12 个，提交与已批准补丁均一致 |
| 原样复用的 Stage 10 模块 | 21 个，逐文件 SHA-256 保持不变 |

公理审计按来源模块计数：

| 来源 | 审查声明数 |
| --- | ---: |
| `GeneralUniformTuran` | 3,095 |
| `UniformTuran` | 3,324 |
| `DensityHalesJewett` | 185 |
| `ShelahHalesJewett` | 18 |

主定理及整个受审查闭包仅使用 Lean 的标准三项：

```text
propext
Classical.choice
Quot.sound
```

其中没有 `sorryAx` 或新增的组合学公理。`Checks/Characterization.lean` 另行展开原目标、原生上确界和 forcing 的量词，以核对实际命题；公理审计同时检查其证明依赖。

本次冻结快照 SHA-256：

```text
755b26f5a5c9145df642600d77c02f123251610045962f40a42a9f9ea69e74f1
```

本轮相对上一 head-selector 检查点新增 14 个数学模块和 3 个检查模块。完整变更清单在 `docs/characterization-change-manifest.json`。既有 `Targets` 和必要方向模块只更新了完成状态的注释，没有修改原定义或已有证明。

## 7. 如何复现与阅读

完整源码包保留固定版本清单、兼容补丁、验证脚本和本轮日志；依赖下载与编译缓存由固定清单重新生成。安装 Lean 4.36.0 后，在解压所得工程根目录运行：

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 scripts/lake.sh update
mapfile -t mathlib_imports < scripts/mathlib-imports.txt
scripts/lake.sh exe cache get "${mathlib_imports[@]}"
python3 scripts/verify.py
```

也可将 `GENERAL_UNIFORM_LEAN_BIN` 指向该版本的可执行文件目录。`scripts/lake.sh update` 应用已记录的两处旧依赖版本兼容补丁；它们没有修改数学定义、假设或结论。

阅读主链可从三个文件开始：

1. `GeneralUniformTuran/Characterization.lean`：原目标与最终等价。
2. `GeneralUniformTuran/NativeSufficiency.lean`：从 FaceLayered 到任意足够大稠密宿主中的真副本。
3. `GeneralUniformTuran/AuxiliaryProductEmbedding.lean`：保留全部匹配旧边的辅助宿主归纳。

定理陈述的独立展开在 `Checks/Characterization.lean`、`Checks/AuxiliaryProductEmbedding.lean` 和 `Checks/NativeProductSelection.lean`。

## 8. 当前完成范围

一般零密度主定理已经闭合。关于主定理，本工程没有留下待补的 head-selector、乘积嵌入、原生概率连接或正则性装配假设。

本检查点完成的是所列主定理及其辅助证明。它没有声称逐条形式化论文的所有应用、所有附带定量估计，或重新验收用户上传综述中与本证明无关的全部模块。论文文字与这些已验证定理逐段对照、整理投稿附录，是此后的写作工作。

形式化维护者：Xizhi Liu。代码与证明开发由 ChatGPT 辅助。

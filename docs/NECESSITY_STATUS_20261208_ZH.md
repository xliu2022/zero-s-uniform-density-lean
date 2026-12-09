# 一般 S-uniform 零密度刻画：必要方向已完成

日期：2026 年 12 月 8 日  
对应论文：*Zero Turán density under general uniformity conditions*，Heng Li、Xizhi Liu。

## 这次完成了哪一步

**一般主定理的必要方向已经完成形式化：**

\[
\pi_{\mathcal S}(F)=0
\quad\Longrightarrow\quad
\mathrm{FL}_{\mathcal S}(F).
\]

证明实际得到它的逆否命题：

\[
\neg\mathrm{FL}_{\mathcal S}(F)
\quad\Longrightarrow\quad
\pi_{\mathcal S}(F)>0.
\]

上一版已经完成有限调色板刻画，但从调色板到稠密宿主的实现仍是一个明确的未证前提 `hreal`。本次给出了真实的混合阶数随机宿主构造，把这个前提消掉。新的最终定理不再要求调用者提供实现性、好着色、集中估计或副本禁用的额外假设。

左侧使用上传综述中的原生 `GeneralUniformTuran.density`。它仍然是从实际有限禁图自由宿主定义的上确界。完整主定理尚未结束：一般的充分方向 `FaceLayered S F → density S {F} = 0` 仍需完成抽取和嵌入。

## 一、完整证明现在怎样连接

### 1. 不分层，就有一套规则能挡住 F

有限核心提供一个固定的正补全调色板。它在所有顶点次序下都不允许 `F` 的面颜色满足边规则。这个调色板先选定，随后同时排除全部次序。

这部分沿用上一版已经验证的 `exists_finite_palette_obstruction`。

### 2. 按这套规则实际造图

对每个实际面独立选颜色。一个 `r` 元集合成为边，当且仅当它按递增顶点次序读到的所有真子面颜色组成合法元组。

不同阶数原本使用不同颜色集合。现在在每个面上先选一份“包含每种阶数颜色的完整记录”，再只读取该面阶数对应的一项。这样的共同有限字母表能直接接入综述原有的产品概率空间。解码后仍然给每个实际面唯一的、类型正确的颜色；共享面没有被拆成不同变量。

`MixedRankAlphabet` 证明编码保留正补全条件，`MixedRankHost` 给出实际超图以及它对原 typed palette 的合法赋色。

### 3. 证明它对所有测试都稠密

这是本次新完成的主要部分。

先把注入的顶点元组按相对次序分组。对其中一组，逐个将未被测试观察到的面颜色替换成条件平均。每次替换时，固定该面以外的顶点，并冻结其他随机变量，剩下的是一批独立的实际面颜色。

对于一个目标面 `A`，其他坐标面 `B` 不会意外读取到同一个活动随机变量：若 `B` 真包含于 `A`，它的阶数更小；若 `B` 不包含于 `A`，其实际像碰到已经固定的外部顶点。这两个分支覆盖不同阶数的所有面。

原测试没有包含 `A`，因此每个测试至少漏掉 `A` 的一个坐标。把测试因素按漏掉的位置分组，就得到可以有限枚举的 omission tests。集中估计同时控制这些测试、全部外部赋值、全部保留面集合和全部正真子面阶数。

**一阶面也在证明内。** 处理方法是把排序限制保留在每个实际面对应的有界函数中，而不强行把它吸收到遗漏坐标的测试里。一阶情形只有多项式多个切片，失败概率有指数衰减，联合估计仍趋于零。

最后用精确的切片求和和条件平均望远镜，把单个切片的误差 `ζ n^q` 合成全宿主的误差 `r! N ζ n^r`，其中 `N` 是真子面坐标数。选择足够小的 `ζ`，便得到指定误差下的原生 `Dense S d eta`。

这条路线复用综述的条件集中和有限平均定理，没有重新走论文中的 Fourier 展开。最终的性质仍是实际宿主满足全部原测试关系。

### 4. 宿主确实没有普通 F 副本

如果宿主含有一个普通注入副本，就可以对其顶点排序，将宿主的实际面颜色拉回，得到 `F` 在某个次序下的合法调色板赋色。与第一步所选的障碍矛盾。

这一步调用已证明的普通副本运输，包含孤立顶点，没有保序嵌入的限制。因此实际构造出来的是通常意义上的 `F`-free 超图。

于是，存在一个固定正数 `d`，可以在任意小误差、任意大阶数要求下构造实际 `F`-free 且 `S` 稠密的宿主。因此 `d` 可容许，原生 Turán 密度至少是 `d>0`。

## 二、关键量词已经按正确顺序证明

对给定正补全有限调色板，已经证明：

\[
\exists d\in(0,1]\quad
\forall\eta>0\quad\forall n_0\quad
\exists n\ge n_0\quad\exists H\quad
\bigl[H\text{ 满足全部 }(d,\eta,\mathcal S)\text{ 测试，且按该调色板合法着色}\bigr].
\]

`d` 在误差和顶点数下界之前选定。它不会随着误差趋零而缩成零。

更一般的共同字母表定理还证明：对固定 `r` 和 `eta>0`，有一个阈值 `N`，在选取颜色集合、调色板、概率权重和测试族之前就能确定。所有 `n≥N` 都存在所需宿主。这里的量词是 `∀r,eta ∃N ∀C,P,w,S,d`，阈值仍允许依赖 `eta`。

最终正密度下界采用保守的

\[
d=|C|^{-N},
\]

其中 `C` 为共同有限字母表，`N` 为真子面坐标数。存在一个合法补全，就为条件平均贡献至少这一正数。当前没有把它识别成论文中精确的最小补全度，也没有将原文 `C n^{-1/4}` 的高概率误差率作为最终定理输出；已经证明的定性实现足以闭合必要方向。

## 三、可直接调用的 Lean 入口

在 `GeneralUniformTuran/MixedRankRealization.lean` 中：

```lean
MixedRankRealization.exists_uniform_dense_threshold
MixedRankRealization.exists_dense_colored_host
MixedRankRealization.paletteRealization
positive_density_of_not_faceLayered
faceLayered_of_density_zero
```

最后两个定理的核心类型为：

```lean
theorem positive_density_of_not_faceLayered
    (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hF : ¬ FaceLayered S F) :
    0 < density S ({⟨n, F⟩} : ForbiddenFamily r)

theorem faceLayered_of_density_zero
    (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hzero : density S ({⟨n, F⟩} : ForbiddenFamily r) = 0) :
    FaceLayered S F
```

这些必要性结论不需要额外的 `r≥2`、properness 或有边前提；主定理要求的范围当然包含在内。完整充要条件的目标仍保留其原来的假设。

本次新增九个数学模块：`MixedRankAlphabet`、`MixedRankHost`、`MixedRankAveraging`、`MixedRankProbability`、`MixedRankCounting`、`MixedRankSliceGeometry`、`MixedRankRandomSlices`、`MixedRankSliceBridge`、`MixedRankRealization`。

## 四、综述代码的实际复用范围

本次新增原样迁入 17 个模块，与此前四个模块合计 **21 个模块、4,997 行**。包括有限调色板权重、条件平均、原概率模型、条件集中、排列后的原测试，以及递增面切片。

21 份文件都与上传源码逐字节一致，清单、字节数和 SHA-256 记录在 `docs/survey-copied-source-manifest.json`。它们已经在当前工具链重新编译。原上传工程保持不变，没有重新验收原工程的全部 984 个模块。

原来的四文件接入说明和有限核心状态保留为历史记录；当前完成状态以本文件、README 及最新验证记录为准。

## 五、验证方式与边界

`Checks/MixedRankRealization.lean` 独立展开检查三个陈述：

1. 固定正密度之后，对每个误差和阶数下界，实际图、实际 typed 面赋色和全部原测试不等式同时成立。
2. 非分层的 `F` 得到任意大的实际稠密宿主，并明确排除任意普通注入副本。
3. 原生密度为零无条件推出 `FaceLayered`。

这些检查都没有实现性、好着色或集中估计前提。传递公理检查同时涵盖新增证明和它们的导入依赖。最终冻结验收的机器记录位于 `verification/verification.json`，包括完整构建、独立陈述运行、依赖版本、传递公理和验收前后源码哈希。

**本版最终验收已通过。** 具体结果如下：

| 项目 | 结果 |
| --- | --- |
| 工具链 | Lean 4.36.0 |
| 本地 Lean 源码 | 67 个文件、12,043 行；57 个数学模块及 10 个检查模块，包含各自根模块 |
| 完整构建 | `GeneralUniformTuran` 与 `Checks` 均成功，7,160 个构建任务 |
| 本地警告 | 0；旧依赖仍有两条已记录的导入弃用提示 |
| 独立检查 | 八个陈述或依赖检查文件逐一运行，再独立运行公理审计 |
| 占位证明 | 源码扫描未发现 `sorry`、`admit` 或新增 `axiom` 声明 |
| 传递公理审计 | 5,052 个声明通过，只使用 `propext`、`Classical.choice`、`Quot.sound` |
| 源码冻结 | 77 个源码、配置、脚本及补丁文件在验收前后哈希相同 |
| 固定依赖 | 12 个依赖提交及源码状态与固定记录一致 |

5,052 是包含导入依赖的声明数，不是本次新增定理数。来源分别为当前工程 1,525、UniformTuran 3,324、DensityHalesJewett 185、ShelahHalesJewett 18。最后两个必要性定理也另外单独检查了实际类型及公理依赖。

独立的全链源码审查见 `docs/MIXED_RANK_REALIZATION_AUDIT.md`。该审查确认了密度与阈值的量词顺序、一阶面、条件环境、事后选择测试、所有顶点次序及普通副本运输，没有发现阻断问题。

完整主定理仍缺一般充分方向：从 `FaceLayered S F` 出发，证明每个正密度的足够大 `S` 稠密宿主都含有 `F`。剩余主要工作是有面颜色的有限选择、顺序修复、一般宿主的正则抽取，以及实际嵌入。已经完成的无头面情形保持有效。

## 六、复现

安装固定的 Lean 4.36.0 后，在解压后的工程目录使用 Bash 运行：

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 scripts/lake.sh update
mapfile -t mathlib_imports < scripts/mathlib-imports.txt
scripts/lake.sh exe cache get "${mathlib_imports[@]}"
python3 scripts/verify.py
```

源码包包含数学源码、检查模块、固定依赖记录、两处兼容补丁、复现脚本及本次验证日志。第三方依赖和工具链按固定版本取得。

形式化维护者：Xizhi Liu。代码与证明开发由 ChatGPT 辅助。

# 参与和验收

## 认领与提交

按 README 的规则自行在任务 Issue 登记范围，登记后即可开始实现。任务清单给出交付物、直接依赖和 Lean 类型，执行说明提供论文位置和证明步骤。维护者按实际验收结果更新进度。 [认领任务](README.md#认领任务) · [提交者自行核验 Lean](README.md#提交者自行核验-lean) · [任务清单](TASKS.md) · [执行说明](执行说明/README.md)

实现文件采用任务表预定的模块和声明。交付记录使用原任务编号，写明范围、运行命令和结果。条件定理列明实际前提。涉及同一工作包的多片计算分别记录闭盒范围。模型和思考档位可随贡献记录。

对原文提出修订时，按[勘误流程](ERRATA.md)提交证据、拟议陈述和受影响的调用。正式公共规格由负责组与使用组共同审阅。

## 任务进度记录

| 字段 | 记录 |
| --- | --- |
| 题面 | 草拟、已审定。维护者确认实际量词、假设、边界和交付类型。 |
| 实现 | 未交付、待核验、已验证。保存运行命令、结果和实际 Lean 声明。 |
| 依赖 | 条件成立、已闭合。条件成立时写出仍需实证的上游声明。 |

工作包的初始状态和直接依赖见任务清单。交付记录沿用原编号，写明实际验证范围与仍需接入的依赖。依赖接入后按验收结果更新状态。 [任务清单](TASKS.md)

## 公开进度页更新

每次众包跟进结束后，维护者同步更新公开进度页。在最新的 `main` 检出运行 `python -B scripts/refresh_progress.py --repo . --output "<网页工作树>/progress-data.js" --require-fresh`，将快照写到 `gh-pages` 的检出目录。提交并推送新快照及新增头像，再核对公开网页页首的快照时间。「Lean行数」统计该快照仍保留的 `.lean` 文件行。合并提交按 PR 作者计入，直接提交按 GitHub 关联作者计入。维护者在原贡献者的 PR 中补验收数据或合批时，最终采用的 Lean 行随该 PR 归原贡献者。跨 PR 推广沿用同一口径。例如 [#178](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/178) 采用 [#174](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/174) 和 [#177](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/177) 的双高度方法，相关证书与证明文件中仍保留的改动行计入 txia36079-bot。四势共用 [#179](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/179) 点对证书的推广也按该文件口径计入原贡献者。 同一规则适用于 [#181](https://github.com/Phat-137/Schwartz-5PointEnergy/pull/181) 的三势共用证书及条件证明的闭合接入。结论被解析定理替代的旧文件归档后，从现行行数中移除，原 PR 仍可查询。主持人委托 Codex 的维护提交按已核实的提交记录计入主持人。 [众包进度页](https://phat-137.github.io/Schwartz-5PointEnergy/)

## 本地构建与交付

在含 `lean-toolchain` 的项目根目录运行命令。首次构建可用 `lake exe cache get` 下载锁定的 Mathlib 缓存。以下命令以 G3-2 为例，执行时填写自己的任务编号。

~~~sh
python scripts/verify_task.py G3-2 --show
python scripts/verify_task.py G3-2 --init
~~~

第一条列出交付文件、声明与可接受的 Lean 类型。第二条在 `.task-drafts/` 生成草稿。可将第一条显示的签名编号传给 `--init` 选择类型。完成证明后，把实现移到登记的交付路径，再执行单任务验收。

## Lean 证明写作

开工前用 `python scripts/verify_task.py 任务编号 --show` 核对交付文件、声明名和完整类型，再看对应执行说明中的论文位置、直接依赖和推导。上游尚未闭合时，沿用已登记的条件签名。遇到原文和题面的差异，按现有勘误流程记录位置、推导和受影响的结论。 [任务清单](TASKS.md) · [分组执行说明](执行说明/README.md) · [勘误](ERRATA.md)

优先调用现有构型、能量定义和共享引理，导入本模块实际需要的接口。用 `calc` 写连续等式和不等式，用带类型的 `have` 写关键中间估计，用 `private theorem` 保存同一文件反复使用的技术引理。弦长、弦长平方和投影坐标之间先用具名等式换算，先给出分母非零、正性和区间条件，再让算术策略收尾。策略耗时集中在一个声明时，先检查展开范围和输入，再按实际需要局部调整资源上限。开发时按模块增量检查，交付时运行原任务编号的验收脚本。

### 长证明的模块化拆分

- **按数学步骤拆文件。** 以有独立意义的结论划分，例如临界方程的推导、非对角消元、对角分支及总定理的组装。相邻的短恒等式、换元和符号整理留在同一证明范围。跨文件调用的引理按需公开，文件内的辅助证明保留在原模块。各文件导入直接依赖，原交付文件组装证明并导出任务表登记的声明。
- **按实际工作量拆认领范围。** 一份可独立认领的交付应是自然定理或封闭数值验证，有确定的 Lean 类型和可执行的验收方法。在原任务 Issue 登记每部分的输入、直接依赖、输出声明、文件和检查命令，沿用原任务编号。只依赖已约定接口的部分可并行，有先后关系的部分按依赖接入。贡献者按 README 在空闲范围留言登记后开工。 [认领规则](README.md#认领任务)

### 并行分片的文件分工

同一个 Issue 汇集认领记录。每份独立投稿登记自己的 Lean 文件和完整声明名，使用单独的分支和 PR。同一认领者合领的小片可共用一个模块，各片保留自己的声明。提交前对照原 Issue 和进行中的 PR，同时核对数学范围与改动文件。相邻闭域的公共面由覆盖证明承接。

以 G4-4 为例，首段和中段可分别使用 `FivePointEnergy/Tasks/G4/Task_G4_4/LowerExponent.lean` 和 `FivePointEnergy/Tasks/G4/Task_G4_4/MiddleExponent.lean`，各自在同名模块的命名空间中声明结论。共用闭盒定理独立交付，分片沿同一个接口实现。最终由汇总 PR 修改 `Task_G4_4.lean` 并导出登记的 `FivePointEnergy.Tasks.G4.Task_G4_4.proof`。若需改动共同引用的定义，在原 Issue 协调后，由一个 PR 统一修改，依赖它的分片随后更新。

### 长数值任务的拆分与重放

按任务清单选择可独立验收的自然定理或闭域。按任务清单规定的批次提交已验收成果，汇总时引用已有定理并检查覆盖。 [大型数值任务认领](TASKS.md#大型数值任务认领)

- **将证书核验接到数学结论。** 外部程序生成候选数据。Lean 在纯数据模块中核验闭项，数学证明调用检查器正确性定理，推出在指定范围内成立的界或严格不等式。汇总模块调用这些已证结论。G1/G4 的实幂与对数复用 C-2，G2 的矩阵和导数按任务规定的有理数据核验，G3 的交叉弦比较复用已验收的解析证明。 [数值验证实现指南](Schwartz五点能量相变_Lean数值验证实现指南.md)
- **G6 以固定母树叶盒登记批次。** 同势、同母根的轻量叶盒须成批交付，逐叶核验。按实际内核耗时和内存确定重计算的内部划分。单个闭项过大时，沿该盒的真实子树分批验证，再合回原认领根盒。交付包括路径解码等式及根盒的 `StrictOnBlock`。能量叶通过 G6 的正确性证明接入 G5 的几何下界。按势汇总时直接调用已验证的分片定理，证明目标域的闭覆盖。需要复现开销时使用已有基准记录的口径。 [分片登记](TASKS.md#大型数值任务认领) · [G6 执行说明](执行说明/G6.md) · [分级基准](G6分级基准.md) · [证书交付](#数值证书)

## 三级验收

| 阶段 | 命令 | 范围 |
| --- | --- | --- |
| 单任务 | `python scripts/verify_task.py G3-2` | 替换为本次任务编号。构建指定交付的模块，用 Lean 比较交付声明的完整类型，并检查传递公理。共享证明沿用原声明的公理审计。 |
| 模块合并 | `lake build` | 默认构建覆盖七组公共题面、公共证明、球面模块、检查器、小型数值回归和公理审计。任务交付模块按 PR 改动单独构建与验收。 |
| 正式发布 | `lake comparator` | 在支持 bubblewrap 的 Linux 环境用维护者基线的可信题面核对目标，并按需用 `lake check` 独立重放默认成果的证明。 |

任务实现可采用任务表登记的条件签名。验收脚本检查全部显式前提，并分别报告条件类型和闭合类型。可运行 `python scripts/verify_task.py G5-2` 核验已有的条件定理。允许的传递公理为 `propext`、`Classical.choice`、`Quot.sound`。维护者使用已审阅版本的任务表、数学规格和审计工具验收提交。

当前 [Comparator 配置](comparator.json)独立核验四条已有结果。各编号日常使用任务验收脚本。主定理、正指数闭右端点、负指数极小化与辅助势结论在各自闭合后接入正式验收。维护者将实际导出这些声明的模块设为 `solution_module`。可信基线应包括题面及传递导入、依赖锁文件、工具链与构建配置。维护者可在该基线导出独立题面，再向提交版传入 `--challenge-from-export`。含证明占位的题面通过 `lake build ComparatorChallenge` 独立构建。独立验收使用无提交者凭据的隔离环境。 [项目公理审计](Verification/ExistingTargets.lean) · [Lean 4.36 Lake 手册](https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/) · [Lean 验收手册](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

## 数值证书

认领数值任务时，先用已证的对称性、已有定理和任务指定的化简，选择归约后一个有清楚边界且能独立交付的空闲范围。在原 Issue 一次登记代表范围、完整覆盖范围、使用的归约和交付定理。逐点、逐盒和逐系数的核验安排在该范围内部，最后汇合为登记的结论。 [归约后的认领范围](TASKS.md#归约后的认领范围)

**完整闭域按登记的 Lean 定理验收，优先用一个 PR 交付。** 证明应覆盖整个登记范围，包括公共边界。轻量的逐点、逐盒或逐系数结果由同一检查器和批次定理汇总。确需分开投稿时，常规的同类轻量部分交付每个 PR 至少 256 个终端叶。叶按检查器实际核验的终端单元计数，例如网格叶、闭子树叶或同类标量证书项。完整闭域按实际叶数交付，收尾批次一次交齐剩余范围，重计算按实际耗时和峰值内存划分。在 PR 记录覆盖范围、实际叶数、Lean 结论和验收结果。 [大型数值任务认领](TASKS.md#大型数值任务认领) · [G6 固定叶盒规则](TASKS.md#g6-计算批次的认领与提交)

从[实现策略表](Schwartz五点能量相变_Lean数值验证实现指南.md#按任务选择实现策略)进入对应任务。先沿登记类型做数学归约，复用已有定理、检查器和证书，再核证剩余闭项。提交时写明采用的策略、覆盖范围、真实依赖及实际运行结果。 [原文策略调整](docs/Schwartz五点能量相变_数值证明策略调整.md) · [认领粒度](TASKS.md#大型数值任务认领)

具名分片的题面位于 `FivePointEnergy/TaskStatements/Numerics/`，交付文件链接和命令见任务表。以下以 G4-4 中段为例。

~~~sh
python scripts/verify_task.py G4-4 --slice MiddleExponent --show
python scripts/verify_task.py G4-4 --slice MiddleExponent --statement
python scripts/verify_task.py G4-4 --slice MiddleExponent
~~~

第一条列出文件、声明、题面和依赖，第二条核验已有交付模板的 `Statement` 与公共题面一致。实现文件中的 `proof : Statement` 后运行第三条，执行本片构建、完整类型比较和传递公理检查。已审定的条件题面保留其前提，整项汇总时再接入实际定理。

其他部分交付先运行 `lake build +完整模块名 +Verification.AxiomAudit`。在验收文件中导入本片模块和 `Verification.AxiomAudit`，用 `example : 登记的完整类型 := 交付声明` 对照题面，再用 `#audit_axioms 交付声明` 核验传递公理，运行 `lake env lean 验收文件.lean`。一份交付包含多个定理时，对照实际提交的声明。完整任务由其汇总模块运行 `verify_task.py`。已通过的分片随原验收记录复用。 [大型数值任务认领](TASKS.md#大型数值任务认领)

提交中记录任务编号、定理和论文位置、精确数据及目标域、证书生成方式、Lean 检查结果。外部程序生成候选数据，Lean 通过正确性定理连接有理计算、舍入和真实结论。闭域验证核对边界、严格余量与分片覆盖。[Lean 数值验证实现指南](Schwartz五点能量相变_Lean数值验证实现指南.md)

G6 叶盒按[任务清单](TASKS.md#保留分片清单)登记势、域版本、母根、固定母树哈希、叶路径、精确端点、检查器版本和证书哈希。G6-3、G6-4 的交付包括固定检查器、正确性证明、真实样本通过及非法数据拒绝。

同类轻量区域叶用一份批次清单和一个 `BatchComparison` 证明交付，共用路径解码和判定正确性。按 [G6 批次文件与声明](TASKS.md#批次文件与声明)编写。实质性单盒计算使用独立模块。以 `g10Sharp-root0-0022020` 为例，先用 `python scripts/verify_task.py G6-9 --slice g10Sharp-root0-0022020 --show` 查看交付模块与声明类型。在与模块同名的命名空间公开根盒 `shardRoot`，交付路径解码 `leaf_decoded`、证书重放 `replayed : PackedShardReplay .g10Sharp shardRoot` 与实数严格比较 `proof : StrictOnBlock .g10Sharp shardRoot`。证书数据放在交付文件或其同名目录下的 Lean 子模块中。

用 `decide +kernel` 核验 `checkPacked accept p b n words = true`，再以 `PackedShardReplay.packed` 结合能量检查器的 `EnergyLeafArithmetic accept` 正确性证明。内部子盒分批核验时，用 `PackedShardReplay.bisect` 或 `PackedShardReplay.quarter` 汇合。阶段性布尔核验结果及复现命令记在原 Issue，三项声明齐备后提交叶盒 PR。 [Lean 题面](FivePointEnergy/TaskStatements/G6.lean)

提交前运行 `python scripts/verify_task.py G6-9 --slice g10Sharp-root0-0022020`。Actions 按叶盒模块及其子模块的改动选片，核验路径、重放与实数结论的完整类型和传递公理。PR 用 `Refs #编号` 关联原 Issue，整势汇总 PR 按目标域覆盖验收。 [G6 执行说明](执行说明/G6.md) · [分级基准](G6分级基准.md)

## 公共接口审阅

公共定义与数学签名由负责组和直接使用组共同审阅。检查证书格式、数值正确性和算术性能由 G6 负责，使用能量下界时由 G5 一并确认。专用于单个不等式或封闭数值证书的证明可采用简洁的局部组织。

| 文件 | 审阅责任 |
| --- | --- |
| `FivePointEnergy/Geometry/`、`FivePointEnergy/Contracts/`、`FivePointEnergy/TaskStatements/` | 数学规格提供组和直接使用组 |
| `FivePointEnergy/G6/` 及生产证书协议 | G6 与相关数学使用组 |
| `Verification/`、`scripts/verify_task.py`、`comparator.json`、构建与 CI 配置 | 仓库维护者 |

[基础 CI](.github/workflows/lean.yml)在 GitHub 托管环境以只读仓库权限运行，执行默认构建、随包源码校验和本次新增或改动的任务交付验收。正式验收使用维护者控制的基线。仓库确定后将实际审阅账号登记到 `CODEOWNERS`，并在主分支启用所需审阅与检查。[代码所有者说明](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-code-owners)

GitHub 托管的 Lean 验收作业最长运行 330 分钟。旧的 PR 检查若因超时取消，维护者进入 **Actions → Lean build → Run workflow**，选择 `main`，填写 PR 编号和当前完整提交 SHA。重放会先核对合并快照中的 PR 提交，再运行同一套改动验收。大型 G6 证书还可按独立重放模块由多台托管 runner 并行检查，再以整根 `BatchComparison` 和传递公理检查作为合并依据。 [Lean 验收工作流](.github/workflows/lean.yml)

任务证明和生产证书放在非默认的 `FivePointEnergyTasks` 库。普通 PR、数值分片 PR 和整势汇总的重放范围，以及提交前的时间与内存预算，见[数值验证实现指南](Schwartz五点能量相变_Lean数值验证实现指南.md#pr-与发布的重放范围)。

项目代码的发布许可和球面几何源码来源见许可登记。 [发布许可登记](Vendor/SOURCE.md#发布许可)

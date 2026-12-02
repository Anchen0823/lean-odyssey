# Lean Odyssey：本科数学形式化闯关游戏

> 项目开发计划 / Codex 执行规格 · v1.2 · GameSkeleton 实施与验收
>
> 项目类型：独立开源教学游戏（暂定名 Lean Odyssey）
>
> 核心技术：Lean 4、Mathlib、lean4game、TypeScript/React（按需扩展）。
>
> 技术基线固定为 GameSkeleton 提交 `b4a0a675`。原样模板已在浏览器中通关，阶段 0–3 已完成。14 个世界、100 关、技能树与中文多目标交互已合入公开主分支并通过 Linux 和 Chrome 验收。阶段 4 从线性映射与核的八关开始。当前批次与验证证据见[任务看板](docs/BOARD.md)和[开发记录](docs/STATUS.md)。

## 1. 项目定位

开发一套中文、可交互、循序渐进的 Lean 4 数学教学游戏，将 Lean 的证明操作与本科数学课程结合。优先复用 Lean Game Server 的开源基础设施，而不是重新实现 Lean 编辑器、语言服务器或证明内核。

不同于只讲基础 tactic 的入门教程，本项目要帮助已经接触 Lean 的学习者克服「会使用自动化，但不会拆解陌生命题」「知道数学证明，却找不到 Mathlib 定理」等问题。

核心教学内容包括：量词与逻辑、有限集合的 `insert` / `erase`、实数不等式、定理检索、类型类、归纳法、有限求和与乘积，以及后续本科数学专业课程。

### 1.1 成功定义

学习者在浏览器中选择关卡、编写真实 Lean 证明、查看实时 proof state、获得渐进式提示并通过独立验证完成关卡。通关后不仅能复现答案，还能在变化题或陌生上下文中迁移所学方法。

### 1.2 设计原则

- 教学顺序先于关卡数量；每关只引入少数核心新概念。
- 真 Lean、真 Mathlib、真证明状态，绝不使用静态模拟结果冒充可玩的游戏。
- 既教授底层逻辑拆解，也教授正确使用标准库和高级自动化。
- 采用中文解释，同时保留原始 Lean tactic、类型、定理名称与错误信息。
- 学习者可在合理范围内使用不同证明方式，不强制与参考答案逐字一致。
- 初期本地可玩优先，后续再考虑公网部署、账户系统与排行榜。

## 2. 用户体验与页面设计

### 2.1 页面结构

| 页面 | 核心内容 |
| --- | --- |
| 首页 | 课程入口、继续学习、最近练习、项目简介 |
| 世界地图 / 技能树 | 课程依赖、解锁状态、完成度、可选路线 |
| 关卡页面 | 题面、Lean 编辑器、实时证明状态、错误诊断、提示、工具箱 |
| Tactic / 定理词典 | 语法、语义、典型场景、例子与相关关卡 |
| 复习页面 | 已完成关卡、错误回顾、未掌握技能、变化题 |
| 成就页面（后续） | 完成课程、挑战模式、独立证明记录 |

v0.1 的入口依次为上游游戏总览、世界介绍和关卡。首页文案写在 `Game.lean`，世界介绍写在世界汇总文件，工具说明随关卡显示在上游工具箱。下图用于讨论学生需要看到的信息，具体布局沿用客户端。最近练习、独立复习页和个性化技能树放在 Phase 3。

### 2.2 关卡页面线框

```text
┌────────────────────────────────────────────────────────────────┐
│ LEAN ODYSSEY            集合群岛 · 第 5 关         进度 / 设置  │
├────────────┬─────────────────────────────────┬─────────────────┤
│ 世界与关卡 │ 题目：从有限集合删除 a 后……     │ 当前目标         │
│ 01 集合    │ 学习目标 / 数学解释 / 已解锁工具 │ s : Finset ℕ     │
│ 02 插入    ├─────────────────────────────────┤ a : ℕ            │
│ 03 删除    │ Lean 编辑器                      │ h : ...          │
│ 04 成员    │ example ... := by                │ ⊢ False          │
│ 05 证明  ◀ │   intro h                       ├─────────────────┤
│ 06 组合    │   ...                           │ 提示 / 定理词典   │
│ 07 挑战    │                                 │ 查看下一条提示   │
├────────────┴─────────────────────────────────┴─────────────────┤
│ 错误信息 / 运行状态                   重置本关 / 下一关          │
└────────────────────────────────────────────────────────────────┘
```

首版在真实界面核对学生能否读出局部假设、当前结论和多个子目标。用中文关卡提示解释目标变化，保留 Lean 原始诊断。需要改动 Infoview 的布局优化排入 Phase 3。

## 3. 完整课程与长期技能树

初期只实现前几个世界，长期规划约 530 关。以下数量是课程规模目标，不是必须机械完成的 KPI，可按教学审查结果调整。

| 世界 | 内容 | 长期规划 | 主要前置 |
| --- | --- | ---: | --- |
| W01 逻辑之森 | 蕴含、合取、析取、否定、全称与存在量词 | 40 | 无 |
| W02 自然数王国 | 自然数运算、递归定义、归纳法 | 40 | W01 基础 |
| W03 代数大陆 | 实数、有理数、多项式、绝对值、不等式 | 45 | W01 基础 |
| W04 集合群岛 | Set、Finset、insert、erase、交并补、基数 | 45 | W01；归纳相关内容需 W02 |
| W05 函数之城 | 函数、单射、满射、双射、复合、逆映射 | 35 | W01、W04 基础 |
| W06 数论矿洞 | 整除、素数、最大公约数、同余 | 45 | W02、W03 部分 |
| W07 组合迷宫 | 有限求和与乘积、排列组合、鸽巢原理 | 45 | W02、W04、W05 部分 |
| W08 线性代数高塔 | 矩阵、向量空间、线性映射、基与维数 | 50 | W03、W05；必要的代数接口 |
| W09 分析之海 | 数列、极限、连续性、微分、积分 | 60 | W03、W05；必要的集合与序结构 |
| W10 抽象代数神殿 | 群、环、域、同态、商结构 | 50 | W03、W05 |
| W11 概率之境 | 离散概率、期望、方差、基本不等式 | 45 | W03、W04、W07；必要的分析 |
| W12 科研竞技场 | 综合证明、算法正确性、论文局部引理 | 30 | 按具体关卡指定 |
| **合计** | | **530** | |

表中的 W 编号用于课程规划。v0.1 将 W01、W03、W04 分别映射为游戏世界 `Logic`、`Algebra`、`Finset`，各自的 `Level` 从 1 编到 6。表中的前置表示教学建议，实施时另行核对游戏实际显示的世界依赖和工具解锁。课程图必须无环，并允许已掌握基础知识的用户选择适合的入口。

```mermaid
flowchart TD
    L[逻辑] --> N[自然数与归纳]
    L --> A[代数与不等式]
    L --> S[集合与有限集合]
    S --> F[函数]
    N --> NT[数论]
    A --> NT
    N --> C[组合]
    S --> C
    F --> C
    A --> LA[线性代数]
    F --> LA
    A --> AN[数学分析]
    F --> AN
    A --> AB[抽象代数]
    F --> AB
    C --> PR[概率]
    AN --> PR
    NT --> R[科研竞技场]
    C --> R
    LA --> R
    AN --> R
    AB --> R
    PR --> R
```

### 3.1 技能树（教学建议）

| 技能组 | 建议学习内容 | 可迁移能力 |
| --- | --- | --- |
| 基础证明 | `intro`、`exact`、`assumption`、`rfl` | 理解目标与上下文 |
| 等式变换 | `rw`、`symm`、`calc`、`congrArg` | 控制变形方向与表达式 |
| 逻辑构造 | `constructor`、`left`、`right`、`cases`、`rcases`、`use` | 拆解命题与量词 |
| 辅助推理 | `have`、`apply`、`specialize`、`by_cases` | 创建引理、利用已知条件 |
| 归纳与反证 | `induction`、`contradiction`、`by_contra` | 结构化复杂证明 |
| 标准库 | `#check`、定理名称规律、`apply?` / `exact?` 等 | 查找、阅读与使用 Mathlib |
| 自动化 | `simp`、`ring`、`omega`、`linarith`、`nlinarith` | 选择合适工具、理解自动化边界 |

具体 tactic 的可用性、交互方式及解锁配置，以锁定的工具链与 lean4game 支持情况为准。

## 4. 证明模式

长期提供四种教学模式；初版先采用 lean4game 已支持的工具解锁和提示配置，不为多模式提前重写游戏内核。

| 模式 | 目标 | 限制与提示 |
| --- | --- | --- |
| 教学模式 | 学习新概念 | 按关卡逐步解锁工具；提供分级提示 |
| 底层模式 | 手动理解命题结构和数学步骤 | 禁止一键完成当前教学目标的高级自动化；提供必要基础引理 |
| 工程模式 | 学习真实 Lean/Mathlib 工作流 | 允许标准库检索与适当自动化；允许多种正确证明 |
| 挑战模式 | 迁移与独立证明 | 不主动展示提示；求解变化题或综合题 |

例如实数不等式 `2 * a * b ≤ a ^ 2 + b ^ 2`，工程模式可以使用 `nlinarith [sq_nonneg (a - b)]`；底层模式则要求学习者自行构造平方非负、建立等式、使用等价变形完成证明。底层模式允许的引理要经过可解性验证，避免限制导致关卡无解。

### 4.1 限制与真实性

- 游戏工具限制是教学规则，而非数学证明可信性的替代品。
- 不能仅靠正则匹配 tactic 名称来宣称严格阻止所有绕过；宏、别名、组合 tactic 及定理调用可能间接实现自动化。
- 首版可以明确标注为教学性限制或荣誉规则；只有实现且测试了真正的强制机制后才称为严格模式。
- 最终通关至少需要原始命题的真实证明；不得因使用合法的不同解法而误判。

## 5. 首批可玩关卡（18 关建议）

首轮集中实现逻辑、实数不等式、有限集合三个模块。以下题面为设计目标，Agent 应根据实际 Mathlib API、教学依赖和参考证明进行调整，并记录变更理由。

| ID | 关卡主题 | 核心练习 |
| --- | --- | --- |
| L01 | 恒等蕴含：P → P | intro、exact |
| L02 | 交换合取：P ∧ Q → Q ∧ P | constructor、And.left/right |
| L03 | 交换析取：P ∨ Q → Q ∨ P | cases、left、right |
| L04 | 双向命题与否定 | constructor、intro、False.elim |
| L05 | 全称量词的使用 | intro、函数应用、specialize |
| L06 | 存在量词的构造与拆解 | use、rcases；展示替代写法 |
| A01 | 平方非负 | 读懂 `sq_nonneg`、`#check` |
| A02 | 等式展开和中间结论 | have、rw、calc；与自动化对比 |
| A03 | 2ab ≤ a²+b² | 由 (a-b)²≥0 构造证明 |
| A04 | x+y=1 时平方和下界 | 利用假设与辅助等式 |
| A05 | 等号条件 x=y | iff 双方向、平方为零 |
| A06 | 不等式变化题 | 不直接复用完整标准答案，训练迁移 |
| S01 | 有限集合及成员关系 | Finset、成员类型、上下文 |
| S02 | insert 的成员关系 | mem_insert 类引理、析取拆解 |
| S03 | erase 的成员关系 | mem_erase 类引理、合取与不等 |
| S04 | 删除后被删元素不属于集合 | 反证、拆解局部假设 |
| S05 | 删除后其余元素的成员关系 | 等价命题、方向选择 |
| S06 | insert/erase 综合变化题 | ext、成员等价、已解锁定理 |

有限集合题不要求用户盲背定理名；应提供定理签名、隐式参数、类型类和具体例子，解释 `.mp` 与 `.mpr`、`Finset.mem_erase.mp h` 等常见用法。关卡需要匹配用户已解锁技能，若 `ext` 等工具尚未教学，先增加教学步骤或换为可行证明。

### 5.1 示例关卡规格

**S04：被删除的元素**

教学目标是让学生读出 `a ∉ s.erase a` 是一个否定命题，并从局部假设中找出矛盾。建议文件为 `Game/Levels/Finset/L04_EraseSelf.lean`。下面是待编译的作者稿，假定本世界已导入相应 Mathlib 模块，并在 S03 介绍了 `Finset.mem_erase`。

```lean
import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 4
Title "被删除的元素"
Introduction "从有限自然数集合 s 中删除 a。证明 a 已不在所得集合中。"

Statement odysseyEraseSelf (s : Finset ℕ) (a : ℕ) : a ∉ s.erase a := by
  Hint "否定命题可以通过引入假设、推出 False 来证明。"
  intro h
  Hint "如果 {h} 成立，删除后的成员必须满足什么条件？"
  Hint (hidden := true) "看看 Finset.mem_erase.mp 给出的合取。第一项与 rfl 能同时成立吗？"
  exact (Finset.mem_erase.mp h).1 rfl

Conclusion "删除后的每个成员都与 a 不同。下一关考察另一个元素 b 的成员关系。"
```

作者在 `Statement … := by` 中给出完整证明，`Hint` 放在对应的证明状态下，学生在浏览器中填写自己的证明。在 S04 检查学生把假设命名为 `hx` 时，提示中的 `{h}` 能否正确指向它。若替代解法产生不同的中间目标，只为需要讲解的路线增加 `Branch`；通过条件仍是证明原命题。通关解释放在 `Conclusion`。

S05 的变化题要求在 `b ≠ a` 的条件下证明 `b ∈ s.erase a ↔ b ∈ s`，检验学生能否同时使用成员引理的两个方向。

## 6. 关卡编写与生成流水线

### 6.1 从一关到一个世界

| 修改位置 | 作者要做的事 | 在游戏中检查 |
| --- | --- | --- |
| `Game/Levels/<World>/Lnn_Name.lean` | 导入 `Game.Metadata` 和所需数学模块，声明 `World`、`Level`、`Title`；编写 `Introduction`、`Statement`、状态提示与 `Conclusion` | 题面与目标一致，提示在预期步骤出现，替代证明也可完成 |
| `Game/Doc/{Tactics,Theorems,Definitions}.lean` | 用 `TacticDoc`、`TheoremDoc`、`DefinitionDoc` 编写中文说明；在引入工具的关卡用 `NewTactic`、`NewTheorem`、`NewDefinition` 声明。引用 Mathlib 的词条文件须自行导入相应模块 | 学生在首次需要工具时能看到签名、用法和例子 |
| `Game/Levels/<World>.lean` | 按编号导入本世界的关卡，再写 `World`、`Title` 和世界介绍 | 地图中的名称与关卡顺序正确 |
| `Game.lean` | 导入各世界汇总文件，填写游戏标题、语言、简介和封面，以 `MakeGame` 收尾 | 从总览进入世界，能导航至新增关卡 |

按模板的导入约定，跨世界复用已完成课程时导入整个世界。两个世界都需要的普通数学定义提取到共享模块，避免交叉导入对方的单个关卡。新增关卡后执行 `lake build` 并刷新浏览器。

作者维护 Lean 题面、主解和提示。[课程清单](curriculum/levels.tsv)将每个稳定 ID 映射到真实关卡、独立证明及建议先修。以删除自身一关为例：

| 稳定 ID | 世界与关号 | 模块 | 独立证明名 | 先修 ID | 模式 |
| --- | --- | --- | --- | --- | --- |
| finset.erase.self | Finset 4 | L04_EraseSelf | eraseSelf | finset.erase.membership | 教学 |

该行还保存学习目标。只有同题的不同模式填写 variant_of，验证脚本会检查它与原题的命题类型。保留已发布关卡的世界标识和编号，以便上游存档能找回原题。

运行 `python scripts/sync_course.py` 从清单更新世界、游戏总入口和独立证明的导入。CI 用 `--check` 检查偏差，再构建并运行 `python scripts/check_course.py`，核对编译后的题面、编号、先修图、模式、独立证明类型及公理依赖。

### 6.2 Agent 生产流程

```mermaid
flowchart TD
    C[课程规划：技能、前置、难度] --> Q[出题：题面与 Lean 命题]
    Q --> S[解题：参考答案与替代解法]
    S --> H[教学：分级提示与错误解释]
    H --> V[独立 Lean 验证]
    V -->|失败| Q
    V -->|通过| R[教学质量及重复题审查]
    R -->|需修改| H
    R -->|通过| I[CI / 浏览器通关测试]
    I -->|通过| P[PR 与课程发布]
```

每个批次建议为 3–8 关，先验证再增加数量。每关要求：数学题面与 Lean 声明一致、清晰目标、合理前置、参考证明、渐进提示、教学工具说明、来源或原创标记。

优先自动检查 ID 冲突、依赖环、缺失前置、缺失解答、重复题面、编译失败、工具版本不兼容。题目文本相似与教学价值需要结合人工或独立审查，不依赖单一相似度分数。

## 7. Lean 与课程质量保证

### 7.1 数学验证

- 固定 Lean/Mathlib/lean4game 兼容版本，记录 `lean-toolchain` 和依赖锁定文件。
- `lake build` 检查每关 `Statement` 内的主解及游戏汇总。另在 `OdysseyProofs/` 为每道正式题验证同签名的纯 Lean 证明，通过 `lake test` 运行；签名须核对，测试禁止引用本关已证明的答案定理。浏览器另测学生实际输入的完成判断。
- 锁定关卡原声明及允许上下文；拒绝通过更改题目、增加任意假设或自定义公理获得通关。
- 对独立参考定理及最终证明审计公理依赖，拒绝 `sorryAx` 和未经批准的公理；区分上游可信教学脚手架与最终答案。
- 如 lean4game 上游采用专门的关卡占位机制，应在可信范围内处理占位；不要因正常教学骨架的占位误判，也不能接受最终证明中的未完成目标。
- 测试正确答案、错误答案、未完成证明、多个合法答案，以及可实施的绕过检测。

### 7.2 教学验证

- 每关只引入 1–2 个主要新技能，复杂关卡拆分为更小练习。
- 检查参考证明是否遵守该关的教学目标和工具限制，而不仅是最短证明。
- 提示从思路、目标结构、定理建议到完整解法逐级深入，不在第一条提示泄露答案。
- 每个核心技能至少有一个变化题；每个世界设置综合挑战。
- 避免把完整目标定理作为该题的现成可用引理，除非关卡目的就是定理检索。
- 检查中文题面、Lean 表达与传统数学语言的语义一致性。

### 7.3 浏览器与运行安全

- 使用真实 Lean 语言服务和交互式 proof state；测试编辑、诊断、完成判断、进度持久化及关卡导航。
- 如果面向公网，不直接将任意用户提供的 Lean 元程序、shell 或文件操作权限交给宿主机；为用户会话设置隔离与资源限制。
- 在没有完成相应安全评估之前，默认本地开发运行，不开启公网任意代码执行服务。
- 后续账号与同步功能需要显式权限、最小化用户数据及可导出的学习进度；初版不必收集个人信息。

## 8. GameSkeleton 工程基线

采用 2026-12-02 核对的模板提交 `b4a0a675`。游戏仓库负责课程、证明和资源，上游 lean4game 提供客户端与运行服务。后续升级应先在分支上重跑示例关、Mathlib 关和浏览器回归。[模板 README](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/README.md)

| 项目 | 模板中的配置 | Lean Odyssey 的改动 |
| --- | --- | --- |
| 工具链与依赖 | `lean-toolchain` 为 `leanprover/lean4:v4.36.0`；Lake 默认按 Lean 版本标签取 GameServer；容器按同标签取 lean4game | 先保持模板版本，启用 `require "leanprover-community" / mathlib @ git leanVersion`。生成并提交项目自己的 `lake-manifest.json`，记录实际解析版本。[Lake 配置](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/lakefile.lean) · [容器镜像](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.devcontainer/Dockerfile) |
| 中文课程 | `Game.lean` 声明 `Languages "en" "de"`；翻译配置的 `sourceLang` 为 `en` | v0.1 直接用中文编写课程。先用 L01 核实客户端接受的中文语言代码，同步设置 `Languages` 和 `.i18n/config.json` 的 `sourceLang`，检查总览、提示、词条与数学符号的显示。记录客户端自带控件实际使用的语言。[游戏入口](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/Game.lean) · [翻译配置](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.i18n/config.json) |
| 本地开发 | VS Code Dev Containers 创建容器后调用 `post-create.sh`，连接后调用 `start-server.sh`，转发 3000 端口 | Windows 首选 Docker + VS Code Dev Containers。在容器中运行 Lake，客户端和 Node 依赖由模板镜像安装。[开发容器配置](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.devcontainer/devcontainer.json) |
| CI 与发布 | PR 与非 main 分支执行构建；main 工作流构建并上传含 `game.zip` 的 `build-for-server-import` artifact，之后可手动导入游戏站 | 继承构建检查，启用 Mathlib 后补缓存与证明测试。初始化依赖后让 CI 使用提交的 manifest，依赖刷新单独评审。v0.1 以本地浏览器验收，发布另行决定。[PR 构建](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.github/workflows/build_non_main.yml) · [主分支工作流](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.github/workflows/build.yml) |
| 许可与素材 | 模板代码采用 MIT；示例图单独采用 CC BY 4.0 | 复制模板时保留版权与许可文本。继续使用示例图时按所引 Robo-Images 说明署名；替换为原创图时登记来源。[代码许可](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/LICENSE) · [图片许可](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/images/LICENSE.md) |

### 8.1 课程仓库布局

下列路径以仓库根目录为起点。课程文件以首发三个世界为例，完整的世界与关卡清单见 curriculum/levels.tsv。

```text
Game.lean                             # 导入世界，设置游戏信息，执行 MakeGame
Game/
  Metadata.lean                       # 导入 GameApi、Game.Doc 和通用依赖
  Doc.lean                            # 汇总词条模块
  Doc/{Tactics,Definitions,Theorems}.lean
  Levels/
    Logic.lean                        # 导入 Logic/ 下六关
    Logic/L01_Identity.lean
    Algebra.lean                      # 对应 A01–A06
    Finset.lean                       # 对应 S01–S06
    Finset/L04_EraseSelf.lean
OdysseyProofs/                        # 独立证明与 Lean 类型、公理审计
curriculum/levels.tsv                 # 稳定 ID、先修与模式
review/                               # 同源复习页面
scripts/                              # 清单同步、安装与浏览器验证
images/                               # 封面、世界图片及授权说明
.i18n/config.json
.devcontainer/                        # 模板本地运行环境
.github/workflows/                    # 构建检查与服务器导入包
lean-toolchain
lakefile.lean
lake-manifest.json                    # 首次解析后由本项目提交
```

游戏共享入口及导入约定见 [Game/Metadata.lean](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/Game/Metadata.lean)。首个世界和关卡分别参照 [世界汇总示例](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/Game/Levels/HelloWorld.lean) 和 [带提示、分支及工具解锁的关卡](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/Game/Levels/HelloWorld/L01_HelloWorld.lean)。首发独立证明和阶段 2 的清单检查都已接入公开 CI。

## 9. 开发路线与阶段验收

### Phase 0 — 从原样模板到中文首关

1. 在现有工作区引入上述提交的模板文件，保留本计划。确认 Docker 可用并安装 VS Code 的 Dev Containers 扩展。用 **Dev Containers: Reopen in Container** 打开项目，等首次构建和服务启动完成。
2. 打开启动日志给出的 `http://localhost:3000/g/local/<容器内小写目录名>`。若容器沿用当前目录名，入口为 `http://localhost:3000/g/local/lean-odessey`。在 HelloWorld 第一关输入 `rw [h]`，观察剩余目标，再输入 `rw [g]` 完成证明。记录工具链、URL 和结果。[启动脚本](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.devcontainer/start-server.sh)
3. 在容器内启用第 8 节的 Mathlib 依赖，然后依次运行以下命令。缓存下载失败时先处理下载问题再重试。提交生成的 manifest 后，日常编辑关卡只需运行 `lake build` 并刷新页面。[首次构建脚本](https://github.com/hhu-adam/GameSkeleton/blob/b4a0a67581d2e7f83d96c86d6a8fac130546479f/.devcontainer/post-create.sh)

   ```sh
   lake update -R --keep-toolchain
   lake exe cache get
   lake build
   ```

4. 新建 Logic 的 L01「恒等蕴含」，把世界接入 `Game.lean`，完成中文配置。在浏览器验证错误输入、`intro h` 后的目标、`exact h` 后的完成状态，以及刷新后的进度。通过后从游戏入口移除模板演示世界，并清理演示词条。

**验收证据**包括原样模板与中文首关的两次通关记录、启用 Mathlib 后的成功构建日志，以及同一环境可复现的 README 步骤。模板示例单独计数，首发清单从 L01 算起。

### Phase 1 — v0.1 可玩游戏（首轮最高优先）

- [x] 三个世界的代表关均可通关，每个世界已补齐六关。A01 检查实数与 `sq_nonneg` 的导入和词条，S01 检查 `Finset ℕ` 的类型与成员符号。
- [x] 按第 5 节组织 18 关，v0.1 最低验收仍为 15 关，三个世界均需可玩。少交的关卡逐项记入待办。
- [x] 每关具备中文解释、前置技能、分级提示和独立参考证明。
- [x] 支持真实编辑器、proof state、错误提示、完成判断和基础进度机制。
- [x] 为 `intro`、`rw`、`constructor`、`use`、`have` 等编写初步词典。
- [x] 完成至少一次真实浏览器端到端通关验证（每个模块至少覆盖代表关卡，另测试跨关卡导航）。

**验收：** 可从首页进入三个模块，正确证明完成关卡，错误证明不会完成，参考解答通过真实 Lean 验证，启动过程可复现。

### Phase 2 — v0.2 课程自动生产（约 50 关）

- 关卡 schema、稳定 ID、技能依赖与世界图。
- 自动生成、独立求解、提示生成、审查、CI 的批次流水线。
- 自动检查关卡元数据、依赖环、缺失解答及重复题。
- 扩展自然数与归纳、集合、函数等核心课程。

**验收：** 使用流水线新增一批关卡并通过自动测试；无须手工修改大量无关文件；任何失败关卡不得自动纳入正式课程。

### Phase 3 — v0.3 游戏体验（约 100 关）

- 世界地图、技能树、课程进度、快速入口及复习模块。
- 优化 Infoview、布局、键盘交互与中文词典。
- 逐步实现多种证明模式，区分软性教学规则与严格限制。
- 完成进度保存、迁移、重置及必要的浏览器测试。

**验收：** 学习者能够选择适当难度，查看已解锁技能，在重复访问时继续学习；模式规则真实有效且有明确边界。

### Phase 4 — v0.5 本科数学课程（约 250 关）

- 扩展数论、组合、线性代数、分析、抽象代数等模块。
- 引入类型类、Mathlib 定理检索及跨课程综合练习。
- 增加同一数学结论的多种形式化证明和错误案例讲解。

**验收：** 已实现的各世界具有完整教学路径、参考解答、变化题与综合挑战，不只是无关联题库。

### Phase 5 — v1.0 完整课程与个性化（约 500–530 关）

- 完成成熟的课程地图与个性化复习计划。
- 按学习者选择和本地错误记录推荐相关关卡；可选 Agent 生成专项练习。
- 新生成关卡仍须走独立验证与质量审查，不允许即时把未验证的题发布为正式关卡。
- 根据实际需求支持独立部署、版本更新、进度导出与可选同步。

**验收：** 具备稳定的完整课程与可持续扩展机制；关卡数量服从质量，可根据教学评估调整目标。

## 10. 首轮交付验收清单

- [x] 在现有工作区初始化独立游戏仓库，记录模板提交、Lean 工具链、Mathlib 和 GameServer 的解析版本。
- [x] 浏览器中成功运行真实游戏服务，而不是仅展示 UI 草图。
- [x] 实时显示 Lean proof state 和诊断信息。
- [x] 完成逻辑、不等式、有限集合三个模块。
- [x] 至少 15 道高质量关卡（建议 18 关）；若预算不足，保留真实完成数量并记录欠项。
- [x] 所有已发布关卡的参考证明通过独立 Lean 验证及必要的公理检查。
- [x] 首批 18 关均有中文说明、渐进提示与可追踪学习目标。阶段 3 的独立挑战另设无提示路线。
- [x] 正确与错误答案测试、代表关卡浏览器测试、跨关卡导航测试。
- [x] 提供可复现的本地启动文档及实际验证结果。
- [x] 维护关卡清单、测试报告、待办看板、commit 或 PR 记录。

如可用额度有限，优先确保真实游戏能启动、题目可玩、证明可信。暂缓定制视觉、排行榜、账户及大量低质量关卡。

## 11. 持续开发与 Git 约定

- Lean Odyssey 已在独立的 [GitHub 公开仓库](https://github.com/Anchen0823/lean-odyssey)开发，沿用 MIT 许可证及模板图片所附的 CC BY 4.0 署名。在线游戏服务的部署单独记录。
- 使用功能分支、PR、CI，避免直接修改已保护的主分支；每完成一个工作包进行测试与提交，已授权远端存在时及时 push。
- `AGENTS.md` 记录开发纪律，`ROADMAP.md` 记录阶段目标，`docs/BOARD.md` 跟踪工作包，`docs/STATUS.md` 记录交付、测试结果及接力位置。
- 每轮报告已完成关卡数、通过验证数、待审查数、测试结果、问题、下一步及 Git commit/PR。
- 不自动公开包含未审查答案、凭据或用户数据的内容；不默认调用收费 API 或部署付费服务。
- 使用上游源码前检查许可证，注明第三方代码和题目来源。不要直接复制未授权的课程内容。

## 12. 直接交给 Codex 的执行指令

```text
你负责实现 Lean Odyssey。本文件是项目初始规格。
请在独立工作区维护真实可玩的 Lean 4 教学游戏，而非静态网页演示。

先核对 ROADMAP.md、docs/BOARD.md、docs/STATUS.md 和公开主分支的最近 CI。
阶段 0–3 的验收已经完成。阶段 4 从线性映射与核推进到数论、组合、分析与抽象代数；从看板选择当前首个未验收批次。
已发布关卡沿用世界标识和关号。教学关保留中文说明、渐进提示与学习目标；挑战关单独登记。

将任务拆为可独立验收的工作包。每个小批次完成后进行编译、数学审查、教学审查与必要的浏览器测试。
必须区分游戏脚手架的占位与学生最终证明，不得将 sorry、未批准公理或改写题面的证明标为通关。
首版复用模板的 Game/Levels、Game/Doc、Dev Container 与客户端。逐关检查教学质量。

每轮：选择任务 → 实现 → 验证 → 更新关卡清单、看板与状态文档
→ commit → 若远端已授权则 push/提交 PR → 检查剩余预算 → 继续下一个任务。

不额外消耗收费 API，不绕过额度和权限限制。遇到无法解决的环境问题时保留证据，
转向可独立完成的课程设计、脚本或测试，但不得宣称真实运行已经成功。
达到执行预算或无法安全继续时保存状态，并输出可供下一轮接力的具体待办。
```

## 13. 长期联动（可选）

MathForge 中经过独立验证、适合教学的研究引理可以转化为 Lean Odyssey 的综合关卡。反过来，Lean Odyssey 的公开课程可用于 MathForge 的开发回归测试，但正式模型比较需单独保留独立测试集。

两个项目未来可共享版本化的 Lean 验证器、定理索引、题目 schema、错误解释与证明产物格式。初期各自独立运行，避免因另一项目尚未完成而阻塞最小交付。

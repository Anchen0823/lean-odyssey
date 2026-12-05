# 怎样复验一个课程批次

在固定工具链的容器或本机游戏目录中运行以下命令。第一次安装依赖时先执行 `bash .devcontainer/post-create.sh` 获取对应导入闭包的 Mathlib 缓存。

```sh
lake build
lake test
python3 scripts/check_course.py
python3 scripts/check_tactics.py
```

`lake build` 编译作者证明和世界图。`lake test` 编译 `OdysseyProofs/` 下独立写出的证法；这些证法仅导入数学库。课程检查读取 `curriculum/levels.tsv` 与实际生成的 `.lake/gamedata/game.json`，核对每个世界的关号、标题、文件覆盖、先修关系和重复题面。随后由 Lean 比较作者与独立证明的类型，并遍历二者的公理依赖，仅接受 propext、Classical.choice 与 Quot.sound。

## 学生交互

在已启动的游戏上使用 Playwright CLI。下面的地址假设克隆目录名为 lean-odyssey，其他名称使用启动日志里的 URL。

```sh
playwright-cli -s=odyssey open http://localhost:3000/g/local/lean-odyssey --browser chrome
playwright-cli -s=odyssey run-code --filename scripts/browser-smoke.js
```

脚本使用新的浏览器上下文，分别检查无效输入、引入变量后的未完成目标、通关、刷新后进度、下一关导航，以及实数和有限集合的代表关。失败时输出当前关卡、已通过的步骤和当时的页面内容。

新增关卡时分配稳定课程 ID，写入 TSV，并在对应世界的独立证明模块中编写同类型定理。Lean 文件的术语、目标或坐标发生变化时，重新执行上述检查，并记录浏览器回归结果。`check_tactics.py` 在各关的导入环境中验证清单上每种未禁用策略的示例证明，包含玩家可以从其他世界解锁的策略。

## 扩展一个世界

先将数学题面、状态提示与作者解写在新的关卡文件中，再在 OdysseyProofs 的对应世界模块中独立解题。新建世界时，将世界介绍写入 Game/Levels/<World>.lean，并在 Game.lean 中声明额外的教学前置。在 curriculum/levels.tsv 登记稳定 ID、关号、模块、独立定理、前置 ID 与学习目标。运行 python scripts/sync_course.py 自动更新世界、总入口和测试导入；用 --check 可只检查差异。构建后执行类型、公理与浏览器验收，整批通过后合入公开主分支。库定义与定理同名时由编译器决定类型，最终清单以 Lean 审计结果为准。

复习页安装后，使用同一个 Playwright 会话运行 scripts/review-smoke.js。它通过真实游戏界面显示一个隐藏提示、提交并完成证明，然后切到同源复习页，检查跨标签页进度更新、提示筛选、刷新、窄屏和键盘进入挑战题。Linux CI 在锁定的上游客户端上运行这两份浏览器测试；本地手工运行时，先用 install-review.mjs 安装静态资源。

进度迁移与备份回归使用 scripts/progress-smoke.js。旧格式夹具在 tests/fixtures/legacy-progress.json，命令会在测试自己的浏览器会话中下载一份真实 JSON，并将它导入另一个新会话后比对证明步骤。

清单的 mode 字段控制复习筛选，variant_of 只用于同一命题的不同证明路线。编译审计要求变体与原题具有相同 Lean 类型。挑战关省略提示，其他路线保留教学提示。scripts/modes-smoke.js 实际检查默认难度下底层路线拒绝直接使用 nlinarith，工程路线接受它，并以 Lean 返回的 completed 判断未完成证明。

技能树复验也在 scripts/review-smoke.js 中。它在常规难度核对技能前置与解锁，使用上游 Game Rules 切换到 relaxed，然后从复习页进入原本锁住的题目。证明工坊测试导入 tests/fixtures/workshop-prerequisites.json 以模拟已完成逻辑和代数的学生。scripts/progress-smoke.js 在独立上下文测试取消重置、清除单关与清除整份游戏，再用实际导出的文件恢复。

OdysseyProofs.lean 同时检查独立证明模块的传递导入，不允许依赖 Game 或 Game 的任何子模块。若需要复现负例，可将该文件复制到临时目录，在开头额外加入 import Game.Levels.Logic，然后执行 lake env lean 指向该副本；应返回非零并指出被引入的游戏模块。

中文目标视图由 scripts/goals-smoke.js 复验。在桌面用 ?lang=zh 打开 L02，检查 P 与 Q 各占一行、目标标签可见。输入 constructor 后，通过键盘进入第二个子目标，再返回当前目标并依次完成证明。check_course.py 同时检查编译世界图的依赖方向，避免新增世界变成早期已发布世界的前置。

开发容器和浏览器 CI 使用同一份 .devcontainer/lean4game-revision 及 fetch-runtime.sh，直接检出指定上游提交。Lean 工具链由 lean-toolchain 锁定，Mathlib 与 GameServer 由 lake-manifest.json 锁定。升级客户端时更新提交号，重跑现有存档和学生端回归。涉及镜像或版本锁的 PR 还将构建实际 Docker 镜像，并在断网条件下检查学生账户、客户端工具和 Lean 版本。

## 个性化复习

用 `node tests/practice-queue.mjs` 检查优先级、旧存档、损坏的时间值、世界解锁、新错误和七天边界。安装复习页后，运行 `playwright-cli run-code --filename scripts/practice-smoke.js`。测试会重新打开含报错的真实证明，核对报错时间保持相同，再完成该关并确认“已复习”使它离开当前队列。测试使用独立浏览器上下文。

## 课程发布兼容性

`python tests/test_course_compatibility.py` 用四个小案例检验兼容规则。`python scripts/check_course.py` 会将整个构建与历史清单逐项比对。旧题面的摘要来自 Lean 输出，包含绑定变量和目标。已发布设计若要调整题意，可增加一个新 ID 和坐标。现有存档回归把旧格式的证明步骤导入、导出并在空白上下文恢复，同时检查当前安装版本声明的兼容范围。

## 浏览器脚本的返回结果

固定版 Playwright CLI 有时会在终端写出 `### Error` 并以零状态退出。Linux CI 逐份保存 run-code 输出，检查唯一的结果段、非空的成功断言列表，以及整份输出中的错误段。本机可用 `python scripts/check_browser_result.py <日志文件>` 复验。CI 会同时传播 CLI 自身的非零退出状态。

## 验收服务器导入包

在 GitHub 的 Course verification 工作流选择目标分支或标签，勾选 package。课程和浏览器验收成功后，工作流将源码、固定依赖的编译产物及游戏元数据打成 game.zip。构建包为每个 Git 依赖生成包含锁定提交、文件索引和公开来源地址的浅检出记录，使 Lake 能在干净机器上核实版本。第二台全新 Linux 机器下载同一产物、核对 SHA-256、解压，运行上游导入器使用的两条命令，并用包中的库检查一份学生证明。

```sh
lake build --no-build
lake build --no-build GameServer
```

工作流临时产物保留三天。对发布标签显式启用打包时，工作流将同一份经过独立复验的 game.zip 及 SHA256SUMS 附到 GitHub Release，供长期下载。包内有复习页、安装脚本和课程目录。在独立运行器里安装静态复习页后，逐项比对其关卡 ID 与课程清单。在自建固定版本客户端的 public 目录安装复习功能后再构建客户端，可记录作答错误。[本地启动](../README.md)

### 发布新课程版本

1. 在发布分支完成课程构建、独立证明、浏览器与兼容性验收。运行 `python scripts/freeze_course.py 1.0.0` 从本次编译的题面生成新快照。命令仅创建新文件。在同一发布版本的检出中，用 `python scripts/freeze_course.py 1.0.0 --check` 复核整个快照。要在后续版本上检验旧关兼容性，运行 `python scripts/check_course.py`。
2. 将新版本及关数登记在 curriculum/version.json，保留原有版本。旧坐标的存档导入及恢复、当前版本号和兼容关数通过浏览器测试后，将已验证的提交合入主分支。
3. 为该主分支提交创建并推送版本标签。运行 `gh workflow run build.yml --ref v1.0.0 -f package=true`。独立运行器验收通过后，工作流重新核对哈希、标签与包内版本号，发布 game.zip 和 SHA256SUMS。收到包后执行 `sha256sum -c SHA256SUMS` 可核对下载内容。

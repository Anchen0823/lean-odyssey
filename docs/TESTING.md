# 怎样复验一个课程批次

在固定工具链的容器或本机游戏目录中运行以下命令。第一次安装依赖时先执行 `bash .devcontainer/post-create.sh` 获取对应导入闭包的 Mathlib 缓存。

```sh
lake build
lake test
python3 scripts/check_course.py
```

`lake build` 编译作者证明和世界图。`lake test` 编译 `OdysseyProofs/` 下独立写出的证法；这些证法仅导入数学库。课程检查读取 `curriculum/levels.tsv` 与实际生成的 `.lake/gamedata/game.json`，核对每个世界的关号、标题、文件覆盖、先修关系和重复题面。随后由 Lean 比较作者与独立证明的类型，并遍历二者的公理依赖，仅接受 propext、Classical.choice 与 Quot.sound。

## 学生交互

在已启动的游戏上使用 Playwright CLI。下面的地址假设克隆目录名为 lean-odyssey，其他名称使用启动日志里的 URL。

```sh
playwright-cli -s=odyssey open http://localhost:3000/g/local/lean-odyssey --browser chrome
playwright-cli -s=odyssey run-code --filename scripts/browser-smoke.js
```

脚本使用新的浏览器上下文，分别检查无效输入、引入变量后的未完成目标、通关、刷新后进度、下一关导航，以及实数和有限集合的代表关。失败时输出当前关卡、已通过的步骤和当时的页面内容。

新增关卡时分配稳定课程 ID，写入 TSV，并在对应世界的独立证明模块中编写同类型定理。Lean 文件的术语、目标或坐标发生变化时，重新执行上述三项检查，并记录浏览器回归结果。

## 扩展一个世界

先将数学题面、状态提示与作者解写在新的关卡文件中，再在 OdysseyProofs 的对应世界模块中独立解题。新建世界时，将世界介绍写入 Game/Levels/<World>.lean，并在 Game.lean 中声明额外的教学前置。在 curriculum/levels.tsv 登记稳定 ID、关号、模块、独立定理、前置 ID 与学习目标。运行 python scripts/sync_course.py 自动更新世界、总入口和测试导入；用 --check 可只检查差异。构建后执行类型、公理与浏览器验收，整批通过后合入公开主分支。库定义与定理同名时由编译器决定类型，最终清单以 Lean 审计结果为准。

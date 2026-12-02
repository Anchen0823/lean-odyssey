# 开发记录与交接

## 2026-12-02 · 初始化

从 hhu-adam/GameSkeleton 的 `b4a0a67581d2e7f83d96c86d6a8fac130546479f` 导入模板，保留代码许可和图片署名。游戏目标仓库为 [Anchen0823/lean-odyssey](https://github.com/Anchen0823/lean-odyssey)。本机已有 Windows Lean 4.36.0；首次检查时 Docker Desktop Linux Engine 未启动。Phase 0 同时检查原样模板构建与匹配版本的客户端。

交接时以 Git 历史和实际测试结果为准。任务入口见 [看板](BOARD.md)。

## 2026-12-02 · 模板验收与首批课程

- 基线 e5c7642 的 Windows 构建完成 125 个任务，Linux 构建也已通过。[CI 记录](https://github.com/Anchen0823/lean-odyssey/actions/runs/46896851745)
- 使用匹配版本 lean4game v4.36.0 的本地服务和真实 Chromium 浏览器。HelloWorld L01 初始目标为 x + x = y；提交 rw [h] 后为 2 + 2 = y；提交 rw [g] 后显示 Level completed，下一关链接可用。
- 原样模板镜像在 Windows 换行上报 invalid toolchain name。已固定 shell 和 lean-toolchain 的 LF 换行及启动脚本可执行位，Docker 镜像重建成功。
- 确认上游客户端语言代码为 zh。已编写三世界各六关、中文词条和独立证明。依赖锁定为 Lean 4.36.0、Mathlib fc4f59e、GameServer 5a20d42。首发证明及浏览器回归的结果在后续条目登记。
- 常规 push/PR 运行锁定依赖的构建和测试。为控制制品体积，服务导入包改为由 workflow_dispatch 的 package 参数显式生成。

## 2026-12-02 · 首发 18 关验收

Windows 本机和 Linux CI 构建了三个中文世界；本机最终 2047 个 Lake 任务成功。18 个独立证明均通过 lake test。课程审计逐关比较编译产物的命题类型，并递归检查 36 个证明的公理依赖，18/18 通过。修正词典语法、导入旧名、测试模块重名与析取引理的解锁位置。独立测试放在 OdysseyProofs/，避开上游 Test 命名冲突。[Linux CI](https://github.com/Anchen0823/lean-odyssey/actions/runs/46899661609)

Chromium 首次跑到通关等待时超时；增加失败页面诊断，重新从全新浏览器上下文跑通全部断言。L01 拒绝未知标识符，单独 intro 后有剩余目标，exact 后通关，刷新保留并可导航 L02。A01 以 exact sq_nonneg _ 通关，S04 以 hx 替代作者使用的假设名完成删除证明。未向公共 Lean 游戏服务器导入，公开仓库提供源码和本地启动方式。复验步骤见 [测试说明](TESTING.md)。

阶段 2 已交付稳定清单与整批审计入口。下一批增加自然数归纳练习，新增世界须沿用同一套测试，并为浏览器增加代表关。

## 2026-12-02 · 阶段 2 首批扩课

首发的两个 Linux CI 均通过，[PR #1](https://github.com/Anchen0823/lean-odyssey/pull/1) 已合入公开主分支。自然数王国增补 8 道题和 8 个独立证明，沿用相同清单与验收脚本。本地 lake build、lake test 和全部 26 个类型与公理审计通过。为 Nat.succ 增加定义词条，世界图提供 Logic → Natural 的学习路径。浏览器回归已纳入 N03 的零与后继归纳证明。

## 2026-12-02 · 七世界扩展

自然数批次的 N03 已在真实浏览器中以归纳证明通关，四世界回归全部通过；[PR #2](https://github.com/Anchen0823/lean-odyssey/pull/2) 已合入公开 main。扩展批次加入集合与谓词、函数与有限运算各 8 关，将总数从 26 提升到 50。新增的独立证明、作者证明和全部 50 关的类型与公理审计通过；显式登记函数等式链使用的传递与对称引理。课程清单现在能生成世界、游戏和测试导入，CI 会检查这些导入是否与清单一致。七世界浏览器回归单独登记。

## 2026-12-02 · 阶段 2 验收与阶段 3 复习界面

[50 关 PR #3](https://github.com/Anchen0823/lean-odyssey/pull/3) 已合入公开 main（58e558d）。全部 50 组作者证明和独立证明已通过命题类型及公理审计。七个世界各一关已在 Chromium 中通关，包括用数学归纳完成奇数求和；本机还验证了错误与未完成证明、刷新进度及导航。两项 Linux CI 均成功。

复习页已接入课程地图，读取上游 game_progress，显示各关已完成、练习中和提示使用情况。真实浏览器试验已观察到跨标签页同步以及刷新后保留的完成状态。第一次无障碍定位测试发现世界筛选器的标签包含选项内容，已将它改为独立关联的 label 并重跑。新的 CI 将在编译检查后用锁定客户端执行学生交互测试。

## 2026-12-02 · 进度持久化回归

真实浏览器通过复习页三组断言：未完成证明与已查看提示跨页签更新，通关后刷新仍可筛选，窄屏下可用键盘进入奇数求和挑战。随后测试旧版 code 字段：经上游上传控件导入 L01 已完成、L02 只完成两步的测试存档，复习页准确显示 1/1；使用上游下载按钮实际导出 JSON，再上传至全新浏览器上下文，恢复了两条原始证明步骤及提示记录。临时浏览器测试与用户实际存档隔离。复验入口为 scripts/progress-smoke.js。

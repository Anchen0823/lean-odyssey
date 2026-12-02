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

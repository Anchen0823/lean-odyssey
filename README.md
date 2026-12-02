# Lean Odyssey

用 Lean 4 交互练习本科数学证明。逻辑之森从 `P → P` 讲到存在量词，代数大陆研究平方非负与等号条件，集合群岛通过插入和删除理解有限集合。前三个世界各有六关。自然数王国另有八关，从后继和递归讲到数学归纳与偶数见证。

## 在本地开始

1. 安装 Docker 和带 Dev Containers 扩展的 VS Code，克隆并打开本仓库。
2. 执行 **Dev Containers: Reopen in Container**。第一次创建容器时会安装 Lean 4.36.0、下载 Mathlib 缓存并构建游戏。
3. 打开启动日志里的本地地址。若目录名为 `lean-odyssey`，地址为 `http://localhost:3000/g/local/lean-odyssey`。选择「逻辑之森」第一关，输入 `intro h` 并执行，查看新目标后再输入 `exact h`。界面语言菜单可切换为中文。

修改课程后，在容器内执行 `lake build` 并刷新浏览器。执行 `lake test` 运行独立证明回归。手动安装的步骤见 [上游运行说明](https://github.com/leanprover-community/lean4game/blob/v4.36.0/doc/game/running_locally.md)。

## 开发

[路线图](ROADMAP.md) · [任务看板](docs/BOARD.md) · [验证与交接](docs/STATUS.md) · [开发约定](AGENTS.md)

基于 [GameSkeleton](https://github.com/hhu-adam/GameSkeleton/tree/b4a0a67581d2e7f83d96c86d6a8fac130546479f)。源码沿用 MIT 许可证，模板插图 © 2024 Robo-Images，使用 CC BY 4.0。[代码许可](LICENSE) · [图片来源与许可](images/LICENSE.md)

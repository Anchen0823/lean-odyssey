# Lean Odyssey

用 Lean 4 逐步练习本科数学证明。课程有 10 个世界、68 个可玩关卡，覆盖 66 个不同题面。两关复用同一题面，分别练习手工拆解与工程自动化。每关的参考证明均有独立验证。

| 世界 | 关数 | 你会证明什么 |
| --- | ---: | --- |
| 逻辑之森 | 6 | 从 P → P 到构造存在量词的见证 |
| 代数大陆 | 6 | 从平方非负推出不等式及等号条件 |
| 集合群岛 | 6 | 删除、插入元素与有限集合相等 |
| 自然数王国 | 8 | 后继、递归、归纳与偶数见证 |
| 集合与谓词 | 8 | 交并差、子集和吸收律 |
| 函数之城 | 8 | 单射、满射、复合及左右逆 |
| 有限求和与乘积 | 8 | 范围递推和前 n 个奇数之和等于 n² |
| 证明工坊 | 3 | 在同一不等式上比较底层和工程路线，再独立完成变式 |
| 量词与反例 | 7 | 从不存在见证到无法交换量词的反例 |
| 像与原像 | 8 | 用见证构造像集成员，并用单、满射分别恢复输入、输出集合 |

## 在本地开始

1. 安装 Docker 和带 Dev Containers 扩展的 VS Code，克隆并打开本仓库。
2. 执行 **Dev Containers: Reopen in Container**。第一次创建容器时会安装 Lean 4.36.0、下载 Mathlib 缓存并构建游戏。
3. 打开启动日志里的本地地址。若目录名为 `lean-odyssey`，地址为 `http://localhost:3000/g/local/lean-odyssey`。选择「逻辑之森」第一关，输入 `intro h` 并执行，查看新目标后再输入 `exact h`。界面语言菜单可切换为中文。

修改课程后，在容器内执行 `lake build` 并刷新浏览器。执行 `lake test` 运行独立证明回归。手动安装的步骤见 [上游运行说明](https://github.com/leanprover-community/lean4game/blob/v4.36.0/doc/game/running_locally.md)。

## 复习与进度

在游戏地图的介绍中点击 **课程复习**。可按世界、学习目标、Lean 命题或本机学习状态筛选，直接返回关卡；看过提示的已通关题也能单独列出。进度沿用同一浏览器、同一地址下的游戏记录。

Dev Container 连接时自动安装复习页。使用上游手动运行方式时，完成构建后执行 `node scripts/install-review.mjs ../leangame/client/public`，再启动客户端。新增关卡后重跑此命令以更新复习目录。自建服务分发复习页时须将生成的 odyssey-review 目录放在客户端公共资源目录。

在复习页的“练习方式”中选择路线。教学路线 A03 提供渐进提示；底层路线要求先把不等式写成平方非负，在默认游戏规则下会检查直接使用的策略；工程路线允许 nlinarith；挑战路线使用新命题并省略提示。每条路线有独立的通关记录。

## 开发

[路线图](ROADMAP.md) · [任务看板](docs/BOARD.md) · [验证与交接](docs/STATUS.md) · [开发约定](AGENTS.md)

基于 [GameSkeleton](https://github.com/hhu-adam/GameSkeleton/tree/b4a0a67581d2e7f83d96c86d6a8fac130546479f)。源码沿用 MIT 许可证，模板插图 © 2024 Robo-Images，使用 CC BY 4.0。[代码许可](LICENSE) · [图片来源与许可](images/LICENSE.md)

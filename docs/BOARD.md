# 任务看板

| 工作包 | 状态 | 证据及交接位置 |
| --- | --- | --- |
| 定理和定义二级分类 | 已移植到叙事版课程 | 468 个定理分入 28 类，127 个定义分入 11 类。课程审计逐关检查完整清单，每类至少六条。 |
| 跨世界策略可用性 | 已修复，共享导入及全课程回归 | [策略审计](../scripts/check_tactics.py)按每关编译清单检查未禁用项，包含其他航线可解锁的策略。浏览器回归覆盖量词第 3 关的 `use x`。 |
| 叙事化课程与新手引导 | 五批源码精修完成，最终 CI 待验收 | 全部 61 个世界及 520/520 关已逐关精修（第五批新增 126 关）；第三批完整 CI 通过，第四批 Partitions/L02 的提示花括号解析错误已在第五批修正。[叙事与教学设计及进度](NARRATIVE-DESIGN.md)。保留正式版坐标、题面、证明、模式及先修关系。 |
| 世界地图平移与缩放 | 本机 Chrome 已验收 | 滚轮围绕鼠标缩放，拖动平移，点击节点进入关卡。回归见 [world-map-smoke.js](../scripts/world-map-smoke.js)。 |
| 入门试学 · 逻辑第 4 关 | 本机浏览器已验收 | 在矛盾分支先用 `exfalso` 看见 False，再用学生实际命名的假设证明它。[关卡](../Game/Levels/Logic/L04_NegateOr.lean) |
| P0 模板与开发环境 | 完成 | 原样 HelloWorld 两步浏览器通关、125 个构建任务、Dev Container 镜像重建见开发记录 |
| P1 三世界首发 | 已合入 | [PR #1](https://github.com/Anchen0823/lean-odyssey/pull/1)，18 关、独立证明和三个代表关的浏览器测试 |
| P2 自然数课程 | 已合入 | [PR #2](https://github.com/Anchen0823/lean-odyssey/pull/2)，累计 26 关；N03 零与后继归纳证明已在浏览器通关 |
| P2 课程清单与三个新世界 | 已合入 | [PR #3](https://github.com/Anchen0823/lean-odyssey/pull/3)，累计 50 关；自动同步导入，50 对类型与公理审计、七个世界的真实浏览器通关及 Linux CI 通过 |
| P3 复习与搜索 | 已合入 [PR #4](https://github.com/Anchen0823/lean-odyssey/pull/4) | 游戏内复习入口、实时进度、提示与世界筛选、键盘操作；见 `scripts/review-smoke.js` |
| P3 验证进度迁移与模式 | 存档回归已合入 [PR #5](https://github.com/Anchen0823/lean-odyssey/pull/5)，三条模式路线已在浏览器验证 | 真实旧版 JSON 已导入、导出并恢复至空白会话；为教学模式、挑战与工具规则编写用户可见的练习 |
| P3 扩充到约 100 关 | 已合入 [100 关 PR #10](https://github.com/Anchen0823/lean-odyssey/pull/10) | 整除与等价关系各新增八关，包含两道无提示挑战；新增中文多目标界面与键盘回归 |
| P3 技能树与学习入口 | 已合入 [PR #8](https://github.com/Anchen0823/lean-odyssey/pull/8) | 依据关卡清单展示先修与后续，常规难度按编译世界图与上一关进度解锁 |
| P4 线性映射与核 | 已合入 [PR #11](https://github.com/Anchen0823/lean-odyssey/pull/11) | 八关和实际坐标核计算，累计 108 关 |
| P4 最大公约数与有限计数 | 已合入 [PR #12](https://github.com/Anchen0823/lean-odyssey/pull/12) | 欧几里得递推、互素消因子、容斥及抽屉原理；累计 124 关 |
| P4 分析与抽象代数 | [PR #14](https://github.com/Anchen0823/lean-odyssey/pull/14) | 数列极限、群同态各九关，四道无提示挑战。浏览器回归含移位序列、平凡核与直积投影 |
| P4 Mathlib 检索 | 已实现 | 通过中文说明、名称或签名检索课程引入的定理，查看锁定版本的原始签名，再进入相应教学关的技能树 |
| P4 同余算术与矩阵 | [PR #16](https://github.com/Anchen0823/lean-odyssey/pull/16) | 中国剩余定理的兼容性、存在性和唯一性；矩形乘法、剪切、线性复合及不可交换实例 |
| P4 二项式与连续性 | [PR #17](https://github.com/Anchen0823/lean-odyssey/pull/17) | 帕斯卡递推和指定大小子集；ε–δ 连续性、数列像、平方与阶跃反例 |
| P4 素因数与多项式 | [PR #18](https://github.com/Anchen0823/lean-odyssey/pull/18) | 保留重数的候选分解证书、素数无穷性、乘积的根及提取两个一次因子 |
| P4 基与维数、环与商 | [PR #19](https://github.com/Anchen0823/lean-odyssey/pull/19) | 坐标重建、换基、维数刚性；理想吸收性、商类判等、降映射与商环之间的同态 |
| P4 微分与积分 | [PR #20](https://github.com/Anchen0823/lean-odyssey/pull/20) | 构造链式求导证书、计算二次函数的临界点；用微积分基本定理从两段相等积分恢复原函数值关系 |
| P4 有限概率与期望 | [PR #21](https://github.com/Anchen0823/lean-odyssey/pull/21) | 共享有限分布模型、事件交集下界、伯努利方差与马尔可夫不等式 |
| P5 个性化复习 | [PR #22](https://github.com/Anchen0823/lean-odyssey/pull/22) | 有效提交的 Lean 错误、按世界选择、间隔七天与解锁条件；固定时钟单测和真实浏览器回归 |
| P5 综合课程首批 | [PR #23](https://github.com/Anchen0823/lean-odyssey/pull/23) | 判定性与真假推理、平面柯西、均方误差分解和最优常数预测，累计 268 关 |
| P5 策略、部分计算、除法与投影 | 已合入 [PR #37](https://github.com/Anchen0823/lean-odyssey/pull/37) | 量词证书、成功见证、强归纳和子空间分解；累计 520 关 |
| P5 耦合、动态规划与约束 | [PR #36](https://github.com/Anchen0823/lean-odyssey/pull/36) | 概率差、最优选择与可行解证书，从整数观测确定特征，累计 484 关 |
| P5 表示、采样与可恢复性 | [PR #35](https://github.com/Anchen0823/lean-odyssey/pull/35) | 二进制编码、插值唯一性、恢复函数及观测纤维，累计 448 关 |
| P5 命题语义与程序正确性 | [PR #34](https://github.com/Anchen0823/lean-odyssey/pull/34) | 用反模型、结构归纳与精确节点计数验证否定范式编译程序，累计 412 关 |
| P5 群作用与子群指数 | [PR #33](https://github.com/Anchen0823/lean-odyssey/pull/33) | 轨道与稳定子、可辨识操作、陪集计数与素数指数子群，累计 394 关 |
| P5 行列式与秩 | [PR #32](https://github.com/Anchen0823/lean-odyssey/pull/32) | 有向体积、换基和不可逆性，降维观测与解码障碍，累计 376 关 |
| P5 度量与级数 | [PR #30](https://github.com/Anchen0823/lean-odyssey/pull/30) | 区分不动点存在、唯一和全局吸引，量化几何级数截断误差，累计 358 关 |
| P5 有限编码与双计数 | [PR #29](https://github.com/Anchen0823/lean-odyssey/pull/29) | 码字的最小容量、二部关系的度数恒等式与负载挑战，累计 340 关 |
| P5 条件概率与协方差 | [PR #28](https://github.com/Anchen0823/lean-odyssey/pull/28) | 全概率、稀有故障后验、方差加法与加权柯西不等式，累计 322 关 |
| P5 划分与无限集合 | [PR #27](https://github.com/Anchen0823/lean-odyssey/pull/27) | 商映射的唯一性、双射运输、无限旅馆与康托对角线，累计 304 关 |
| P5 数列递推与模幂 | [PR #25](https://github.com/Anchen0823/lean-odyssey/pull/25) | 斐波那契倍增和平方和、降指数、欧拉定理和共同周期，累计 286 关 |
| P5 课程版本 | [PR #24](https://github.com/Anchen0823/lean-odyssey/pull/24) | 发布坐标和编译题面逐项比对，旧存档通过导入、导出和恢复回归 |
| P5 教学评估与覆盖 | [评估方法及样本](TEACHING-REVIEW.md) | 自动验证不同学科的覆盖、实际错误和部分解；真人采样待开展 |
| P5 发布部署 | [v1.0.0 发行验收](https://github.com/Anchen0823/lean-odyssey/actions/runs/46966960346) | 从稳定标签生成游戏包，独立运行器核对哈希、复验游戏和复习目录。[正式资产](https://github.com/Anchen0823/lean-odyssey/releases/tag/v1.0.0) · [358 关历史部署验收](https://github.com/Anchen0823/lean-odyssey/actions/runs/46952403787) |

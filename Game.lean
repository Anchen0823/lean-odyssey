import Game.Levels.Logic
import Game.Levels.Algebra
import Game.Levels.Finset
import Game.Levels.Natural
import Game.Levels.Sets
import Game.Levels.Functions
import Game.Levels.BigOps
import Game.Levels.Modes
import Game.Levels.Quantifiers
import Game.Levels.SetMaps
import Game.Levels.Distance
import Game.Levels.Invariants
import Game.Levels.Divisibility
import Game.Levels.Relations
import Game.Levels.LinearMaps
import Game.Levels.Gcd
import Game.Levels.Counting
import Game.Levels.Limits
import Game.Levels.GroupMaps
import Game.Levels.Congruences
import Game.Levels.Matrices
import Game.Levels.Binomial
import Game.Levels.Continuity
import Game.Levels.PrimeFactors
import Game.Levels.PolynomialRoots
import Game.Levels.Bases
import Game.Levels.QuotientRings
import Game.Levels.Derivatives
import Game.Levels.Integrals
import Game.Levels.FiniteEvents
import Game.Levels.Expectation
import Game.Levels.Decisions
import Game.Levels.LeastSquares
import Game.Levels.Fibonacci
import Game.Levels.ModularPowers
import Game.Levels.Partitions
import Game.Levels.Bijections
import Game.Levels.Conditioning
import Game.Levels.Covariance
import Game.Levels.ModelCounts
import Game.Levels.Incidence
import Game.Levels.MetricGeometry
import Game.Levels.Series
import Game.Levels.Determinants
import Game.Levels.RankNullity
import Game.Levels.GroupActions
import Game.Levels.CosetIndex
import Game.Levels.FormulaSemantics
import Game.Levels.Normalization
import Game.Levels.BinaryCoding
import Game.Levels.Interpolation
import Game.Levels.Retractions
import Game.Levels.FiberClosure
import Game.Levels.Couplings
import Game.Levels.PathOptimization
import Game.Levels.IntervalFeasibility
import Game.Levels.RingCharacteristic
import Game.Levels.StrategyGames
import Game.Levels.PartialMaps
import Game.Levels.CertifiedDivision
import Game.Levels.LinearProjections

Title "Lean Odyssey · 本科数学证明之旅"
Introduction "# 失落的航图\n\n一场风暴过后，连接各地的航图散落在不同的数学世界。灯塔熄灭，港口失去联系，许多古老的记录也已无法核实。\n\n引路人林舟在港口等你。他递来一本空白航海日志：「我们沿着旧航线去看看。别急着相信记录上的结论，先找出能证明它的依据。」\n\n在这段旅程中，Lean 是你的证明检查工具。每完成一关，就为日志添上一份可以核验的数学证明。\n\n## 第一次使用 Lean？\n\n从地图上的「逻辑之森」第 1 关开始。左侧的对象和假设是你已经拥有的信息，「目标」是接下来需要证明的命题。输入一条策略，执行后观察目标与假设如何变化。只有所有目标都完成，才算通关。报错不代表你必须重来；读懂它，修改当前步骤即可。\n\n卡住时先看看目标最外层的符号，再查找已有假设或已解锁的定理。教学关的提示会从思路逐步过渡到具体写法；无提示挑战则留给你独立尝试。\n\n## 选择自己的航线\n\n- **想打牢 Lean 基础：** 逻辑之森 → 自然数王国，练习定义、归纳与见证。\n- **想学会拆解数学条件：** 逻辑之森 → 集合群岛 → 集合与谓词 → 函数之城，理解集合、映射与逆。\n- **想练本科数学证明：** 逻辑之森 → 代数大陆，随后可进入距离与极限，或在满足先修后探索数论、线性代数和概率。\n- **想练算法正确性证明：** 先掌握逻辑、归纳和不变量，再沿地图前往公式规范化、二进制记录、路径优化或商余算法。\n\n这些是建议路线，不是额外的解锁条件。地图会根据已有进度显示可探索的世界。你可以随时回到此前的关卡。\n\n打开[个性化复习](/odyssey-review/index.html#practice)，按本机记录选择下一次练习；在[课程复习](/odyssey-review/index.html)查找曾经卡住或看过提示的关卡；用[技能树](/odyssey-review/index.html#skills)查看每道题的先修和后续应用。"
Conclusion "你已经为航图留下了一份份可以核验的记录。回到熟悉的航线，试着独立完成一道挑战，并说明究竟是哪条假设保证了结论。例如，去掉多项式的次数上界后，原来的采样还足以确定它吗？能独立发现缺失的条件，也是旅程的重要收获。"
Info "题目与提示为本项目原创。项目基于 GameSkeleton 与 lean4game。源码与开发记录见 [GitHub](https://github.com/Anchen0823/lean-odyssey)。"
Languages "zh"
Settings (printGoalText := true) (unbundleHyps := true)
CaptionShort "修复失落航图，学会用 Lean 证明数学"
CaptionLong "与引路人林舟一起探索十二个数学方向。由简单逻辑和自然数归纳起步，走向线性代数、分析、概率和算法正确性；每一步都由 Lean 核验。"
CoverImage "images/cover.png"
Dependency Logic → Algebra
Dependency Logic → Finset
Dependency Logic → Natural
Dependency Finset → Sets → Functions
Dependency Functions → SetMaps
Dependency Logic → Quantifiers
Dependency Algebra → Modes
Dependency Natural → Divisibility
Dependency Algebra → Divisibility
Dependency Functions → Relations
Dependency Functions → LinearMaps
Dependency Divisibility → Gcd
Dependency Finset → Counting
Dependency Distance → Limits
Dependency Functions → GroupMaps
Dependency Gcd → Congruences
Dependency Relations → Congruences
Dependency LinearMaps → Matrices
Dependency BigOps → Matrices
Dependency Counting → Binomial
Dependency BigOps → Binomial
Dependency Limits → Continuity
Dependency Gcd → PrimeFactors
Dependency Divisibility → PolynomialRoots
Dependency Invariants → Fibonacci
Dependency Gcd → Fibonacci
Dependency PrimeFactors → ModularPowers
Dependency Congruences → ModularPowers
Dependency Quantifiers → Decisions
Dependency Expectation → LeastSquares
Dependency Distance → LeastSquares
Dependency Counting → FiniteEvents
Dependency BigOps → FiniteEvents
Dependency FiniteEvents → Expectation
Dependency Continuity → Derivatives
Dependency Derivatives → Integrals
Dependency Matrices → Bases
Dependency GroupMaps → QuotientRings
Dependency Congruences → QuotientRings
Dependency Relations → Partitions
Dependency Functions → Partitions
Dependency Partitions → Bijections
Dependency FiniteEvents → Conditioning
Dependency Expectation → Conditioning
Dependency LeastSquares → Covariance
Dependency Expectation → Covariance
Dependency Bijections → ModelCounts
Dependency Counting → ModelCounts
Dependency ModelCounts → Incidence
Dependency Continuity → MetricGeometry
Dependency Limits → Series
Dependency BigOps → Series
Dependency Matrices → Determinants
Dependency Bases → RankNullity
Dependency LinearMaps → RankNullity
Dependency GroupMaps → GroupActions
Dependency Partitions → GroupActions
Dependency GroupActions → CosetIndex
Dependency Decisions → FormulaSemantics
Dependency FormulaSemantics → Normalization
Dependency Invariants → Normalization
Dependency Natural → BinaryCoding
Dependency ModelCounts → BinaryCoding
Dependency PolynomialRoots → Interpolation
Dependency Bijections → Retractions
Dependency SetMaps → FiberClosure
Dependency Retractions → FiberClosure
Dependency Conditioning → Couplings
Dependency Covariance → Couplings
Dependency Normalization → PathOptimization
Dependency Invariants → PathOptimization
Dependency Distance → IntervalFeasibility
Dependency QuotientRings → RingCharacteristic
Dependency PrimeFactors → RingCharacteristic
Dependency FormulaSemantics → StrategyGames
Dependency Quantifiers → StrategyGames
Dependency Retractions → PartialMaps
Dependency BinaryCoding → CertifiedDivision
Dependency RankNullity → LinearProjections
Dependency Retractions → LinearProjections
Dependency Algebra → Distance
Dependency Natural → Invariants
Dependency Natural → BigOps
Dependency Finset → BigOps

MakeGame

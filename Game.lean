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
Introduction "从逻辑之森开始。在每关输入一行证明，执行后读出新的目标。遇到陌生的点号、括号或箭头，可翻[证明写法速查](/odyssey-review/syntax.html)。完成逻辑基础后，选择自然数、实数不等式或有限集合，再沿地图进入函数、数论与组合。后续路线可以证明几何级数的误差界、判断投影能恢复哪些信息，或验证路径最优化程序。打开[个性化复习](/odyssey-review/index.html#practice)按本机记录选择下一次练习。用[课程复习](/odyssey-review/index.html)查找正在练习或看过提示的关卡；打开[技能树](/odyssey-review/index.html#skills)查看每道题的先修和后续应用。"
Conclusion "回到你熟悉的一条路线，选一道无提示挑战，试着说明哪个假设让结论成立。例如，去掉多项式的次数上界后，原来的采样还足以确定它吗？"
Info "题目与提示为本项目原创。游戏中可随时翻阅[证明写法速查](/odyssey-review/syntax.html)。项目基于 GameSkeleton 与 lean4game。源码与开发记录见 [GitHub](https://github.com/Anchen0823/lean-odyssey)。"
Languages "zh"
Settings (printGoalText := true) (unbundleHyps := true)
CaptionShort "用 Lean 学会拆解本科数学证明"
CaptionLong "十二个数学方向，从逻辑推理、归纳与集合到线性代数、分析、概率和算法验证。逐步提交证明，读出 Lean 给出的新目标。"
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

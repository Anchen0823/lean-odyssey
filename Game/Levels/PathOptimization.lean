import Game.Levels.PathOptimization.L01_SkipAll
import Game.Levels.PathOptimization.L02_AdjacentConflict
import Game.Levels.PathOptimization.L03_NumericalOptimum
import Game.Levels.PathOptimization.L04_SkippingBound
import Game.Levels.PathOptimization.L05_EveryScoreBounded
import Game.Levels.PathOptimization.L06_AttainOptimum
import Game.Levels.PathOptimization.L07_TwoScoreInvariant
import Game.Levels.PathOptimization.L08_GreedyCounterfamily
import Game.Levels.PathOptimization.L09_CertifiedScore

World "PathOptimization"
Title "路径选择与动态规划"
Introduction "群岛间的补给航线有一项限制：相邻的停靠点不能同时选择。调度员想在这个约束下获取最大的总收益。\n\n从可行性和小例子出发，证明递推上界并构造达到上界的选择，再通过反例解释贪心方法的局限，最后验证单遍求值的规格。"
Conclusion "你不仅找到了一条最优航线，还证明了没有其他可行方案更好。这是从数学递推走向算法正确性证明的一次综合练习。"

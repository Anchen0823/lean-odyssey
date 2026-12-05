import Game.Levels.LeastSquares.L01_LagrangeIdentity
import Game.Levels.LeastSquares.L02_PlanarCauchy
import Game.Levels.LeastSquares.L03_CauchyEquality
import Game.Levels.LeastSquares.L04_OrderedPairing
import Game.Levels.LeastSquares.L05_ThreeResiduals
import Game.Levels.LeastSquares.L06_WeightedLoss
import Game.Levels.LeastSquares.L07_LargestBernoulliVariance
import Game.Levels.LeastSquares.L08_BiasVariance
import Game.Levels.LeastSquares.L09_UniqueBestPredictor

World "LeastSquares"
Title "平方证书与最优预测"
Introduction "测量站有多份互不相同的观测记录。工程师需要选一个预测值，使平均平方误差尽可能小。\n\n从点积和平方界出发，练习误差分解、最优常数预测及其唯一性。这里的重点是证明一个候选方案确实最优，而不是只计算一个数值。"
Conclusion "最优预测已经有了证明。把误差拆成与选择无关的部分和非负偏差，是许多优化问题中的通用方法。"

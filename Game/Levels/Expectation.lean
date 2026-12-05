import Game.Levels.Expectation.L01_MeanConstant
import Game.Levels.Expectation.L02_IndicatorMean
import Game.Levels.Expectation.L03_MeanAdd
import Game.Levels.Expectation.L04_MeanScale
import Game.Levels.Expectation.L05_MeanOrder
import Game.Levels.Expectation.L06_CoinPayout
import Game.Levels.Expectation.L07_VarianceNonnegative
import Game.Levels.Expectation.L08_BernoulliVariance
import Game.Levels.Expectation.L09_MarkovBound

World "Expectation"
Title "期望、方差与尾部概率"
Introduction "气象站记录了不同天气下的运输收益。单次观测并不能代表整体，调度员想比较长期的平均收益和风险。\n\n学习期望的线性与单调性，计算简单分布的方差，最后用马尔可夫不等式控制尾部概率。"
Conclusion "平均值与波动描述的是不同的信息。后续的最优预测、条件概率和协方差会把这些量用到更具体的推断中。"

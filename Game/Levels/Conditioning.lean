import Game.Levels.Conditioning.L01_JointBound
import Game.Levels.Conditioning.L02_ConditionalBounds
import Game.Levels.Conditioning.L03_MultiplyCondition
import Game.Levels.Conditioning.L04_GivenItself
import Game.Levels.Conditioning.L05_SplitEvent
import Game.Levels.Conditioning.L06_TotalProbability
import Game.Levels.Conditioning.L07_IndependentCondition
import Game.Levels.Conditioning.L08_ReverseCondition
import Game.Levels.Conditioning.L09_AlarmPosterior

World "Conditioning"
Title "条件概率与贝叶斯推断"
Introduction "气象站收到一条报警，但报警可能来自真正的故障，也可能只是误报。仅凭报警出现，不能立刻断定故障发生。\n\n从条件概率的定义出发，研究事件拆分、全概率与独立性，再通过贝叶斯公式计算报警后的故障概率。"
Conclusion "你已能区分故障时出现报警的概率与报警后确实故障的概率。先验信息和误报率都不能忽略。"

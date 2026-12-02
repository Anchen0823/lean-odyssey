import Game.Levels.IntervalFeasibility.L01_LowerEnvelope
import Game.Levels.IntervalFeasibility.L02_UpperEnvelope
import Game.Levels.IntervalFeasibility.L03_ClosedIntervalFeasible
import Game.Levels.IntervalFeasibility.L04_InteriorWitness
import Game.Levels.IntervalFeasibility.L05_CompensateShift
import Game.Levels.IntervalFeasibility.L06_FourBounds
import Game.Levels.IntervalFeasibility.L07_RobustMargin
import Game.Levels.IntervalFeasibility.L08_EliminatePair
import Game.Levels.IntervalFeasibility.L09_UniqueCenter

World "IntervalFeasibility"
Title "区间约束与可行解"
Introduction "把几组上下界压缩成一个区间，再求出满足预算与平移要求的实数见证。"
Conclusion "你已能消去中间变量，并求出区间内最大的对称安全余量。"

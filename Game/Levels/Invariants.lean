import Game.Levels.Invariants.L01_Constant
import Game.Levels.Invariants.L02_UnitStep
import Game.Levels.Invariants.L03_SameOrbit
import Game.Levels.Invariants.L04_Coupled
import Game.Levels.Invariants.L05_TwoSteps
import Game.Levels.Invariants.L06_Nondecreasing
import Game.Levels.Invariants.L07_Envelope
import Game.Levels.Invariants.L08_Conservation

World "Invariants"
Title "归纳与不变量"
Introduction "把序列看作逐步更新的系统。先从相邻项关系得到全程规律，再处理两个递推之间的耦合与守恒。"
Conclusion "归纳命题要保留下一步将要用到的信息。一个量、两个性质的合取，或两个计数器的总和都可以担任不变量。"

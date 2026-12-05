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
Introduction "王国有一台每日更新的航程计数器。虽然读数一直变化，有些关系却从第一天到最后一天始终不变。\n\n从相邻项关系入手，使用归纳证明全程规律，并练习同时保留两个互相依赖的性质。"
Conclusion "计数器的长期规律已核验。归纳命题应保留下一步真正需要的信息，这就是你之后验证递推程序和动态规划的起点。"

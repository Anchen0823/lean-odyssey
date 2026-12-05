import Game.Levels.GroupActions.L01_ReachWitness
import Game.Levels.GroupActions.L02_ReverseReach
import Game.Levels.GroupActions.L03_ComposeRoute
import Game.Levels.GroupActions.L04_StabilizerClosure
import Game.Levels.GroupActions.L05_SameObservation
import Game.Levels.GroupActions.L06_OrbitOverlap
import Game.Levels.GroupActions.L07_OrbitMultiplicity
import Game.Levels.GroupActions.L08_PrimeOrbit
import Game.Levels.GroupActions.L09_IdentifyOperation

World "GroupActions"
Title "群作用与可辨识性"
Introduction "神殿的机关可以旋转、交换和重新排列。同一个操作作用在不同状态上，可能留下不同的痕迹，也可能完全无法察觉。\n\n通过群作用研究轨道、稳定子和观测碰撞，最后判断何时一个状态足以辨认所施加的操作。"
Conclusion "你能区分可以相互到达的状态，以及使某个状态保持不变的操作。接下来用陪集与指数进一步计数。"

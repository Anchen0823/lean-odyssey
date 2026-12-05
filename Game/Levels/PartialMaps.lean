import Game.Levels.PartialMaps.L01_StopAtFailure
import Game.Levels.PartialMaps.L02_TwoSuccesses
import Game.Levels.PartialMaps.L03_RecoverIntermediate
import Game.Levels.PartialMaps.L04_LiftTotalIdentity
import Game.Levels.PartialMaps.L05_RegroupPipeline
import Game.Levels.PartialMaps.L06_WhereDefined
import Game.Levels.PartialMaps.L07_OneTraceOutput
import Game.Levels.PartialMaps.L08_OrderChangesBehavior
import Game.Levels.PartialMaps.L09_PartialRoundTrip

World "PartialMaps"
Title "部分函数与成功轨迹"
Introduction "函数之城的转运程序并非每次都成功。某个环节可能返回失败，只有所有步骤成功，货物才会抵达目的地。\n\n从部分函数的成功与失败入手，追踪中间见证和复合顺序，最后验证成功轨迹以及部分编码的双向恢复。"
Conclusion "你现在能解释程序为何成功、成功时经过哪些中间状态，以及何时可以恢复输入。失败与成功都应在规格中得到体现。"

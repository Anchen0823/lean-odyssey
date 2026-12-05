import Game.Levels.Retractions.L01_EncodingInjective
import Game.Levels.Retractions.L02_ProjectionOnto
import Game.Levels.Retractions.L03_StackRecoveries
import Game.Levels.Retractions.L04_IdempotentProjection
import Game.Levels.Retractions.L05_FixedIffImage
import Game.Levels.Retractions.L06_FiberAgreement
import Game.Levels.Retractions.L07_OutsideMayDiffer
import Game.Levels.Retractions.L08_SplitIdempotent
import Game.Levels.Retractions.L09_NeedDefault

World "Retractions"
Title "恢复函数与幂等投影"
Introduction "函数之城需要一套把货物编号编码后再恢复的系统。工程师发现，有些变换可以完全撤销，有些只能在特定范围内恢复。\n\n从左逆、右逆和复合恢复入手，研究幂等映射的固定点与像，并检查空类型等边界情况。"
Conclusion "你能判断恢复规则在哪些输入上有保证。像之外的恢复值不一定唯一，这一点在集合补全、部分函数和投影中都很重要。"

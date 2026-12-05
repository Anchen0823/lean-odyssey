import Game.Levels.BinaryCoding.L01_AttachZero
import Game.Levels.BinaryCoding.L02_AttachOne
import Game.Levels.BinaryCoding.L03_RecoverLowBit
import Game.Levels.BinaryCoding.L04_RecoverHigh
import Game.Levels.BinaryCoding.L05_CodeThirteen
import Game.Levels.BinaryCoding.L06_WidthBound
import Game.Levels.BinaryCoding.L07_JoinFields
import Game.Levels.BinaryCoding.L08_RoundTrip
import Game.Levels.BinaryCoding.L09_FixedWidthUnique

World "BinaryCoding"
Title "二进制记录与递归"
Introduction "王国的通信站改用二进制记录里程和物资。发出的记录必须能被准确解码，拼接后的字段也不能互相混淆。\n\n练习追加二进制位、恢复高低位、检查宽度约束，再证明编码往返和同宽记录的唯一性。"
Conclusion "位串传输的基本规律已得到证明。它们将在商余算法中继续出现，而唯一恢复的思想也适用于其他编码系统。"

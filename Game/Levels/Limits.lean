import Game.Levels.Limits.L01_Threshold
import Game.Levels.Limits.L02_ConstantSeq
import Game.Levels.Limits.L03_EventuallyFixed
import Game.Levels.Limits.L04_ShiftIndex
import Game.Levels.Limits.L05_PositiveTail
import Game.Levels.Limits.L06_SumLimit
import Game.Levels.Limits.L07_ReciprocalTail
import Game.Levels.Limits.L08_UniqueLimit
import Game.Levels.Limits.L09_SqueezeZero

World "Limits"
Title "数列极限"
Introduction "远航进入分析之海。灯塔信号越来越接近一个稳定读数，但绘图师需要一份比肉眼观察更可靠的保证。\n\n用 ε–N 定义描述数列极限：先给出任意正误差 ε，再选择足够大的阈值 N。练习移位、求和、倒数列的阈值构造，并验证极限唯一性和夹逼结论。"
Conclusion "你已能把「越来越接近」说成可以检查的量词和误差界。下一步将把这种方法用于函数的连续性和无穷级数。"

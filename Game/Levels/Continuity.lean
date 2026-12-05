import Game.Levels.Continuity.L01_Radius
import Game.Levels.Continuity.L02_IdentityMap
import Game.Levels.Continuity.L03_Translation
import Game.Levels.Continuity.L04_AbsoluteValue
import Game.Levels.Continuity.L05_Triple
import Game.Levels.Continuity.L06_ComposeMaps
import Game.Levels.Continuity.L07_SequenceImage
import Game.Levels.Continuity.L08_SquareAtZero
import Game.Levels.Continuity.L09_JumpAtZero

World "Continuity"
Title "实函数的连续性"
Introduction "海图绘制器要把位置转换成信号值。绘图师需要保证：只要输入足够接近某点，输出误差就能控制在指定范围内。\n\n用 ε–δ 定义显式选择半径，从简单函数走到复合和数列的像，最后通过阶跃函数检验连续性为什么可能失效。"
Conclusion "你已能构造连续性的误差半径，也知道何时能用反例推翻它。之后将用连续性研究变化率和积分。"

import Game.Levels.Binomial.L01_Boundaries
import Game.Levels.Binomial.L02_OutsideRow
import Game.Levels.Binomial.L03_Pascal
import Game.Levels.Binomial.L04_ComplementSize
import Game.Levels.Binomial.L05_CountSubsets
import Game.Levels.Binomial.L06_MarkedMember
import Game.Levels.Binomial.L07_AdjacentPairs
import Game.Levels.Binomial.L08_RowTotal
import Game.Levels.Binomial.L09_FreshLayer

World "Binomial"
Title "二项式系数与分层计数"
Introduction "组合迷宫的每道门要求从若干枚钥匙中选出指定数量。守门人想知道各种选择有多少种，以及新加入一枚钥匙会怎样改变答案。\n\n用固定大小的子集解释二项式系数，证明帕斯卡递推、行和，以及带标记成员的计数关系。"
Conclusion "你已经能从不同角度计算同一批选择，并用是否包含新元素建立递推。这些方法会继续用于有限概率与双计数。"

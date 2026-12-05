import Game.Levels.BigOps.L01_EmptySum
import Game.Levels.BigOps.L02_Single
import Game.Levels.BigOps.L03_InsertTerm
import Game.Levels.BigOps.L04_Range
import Game.Levels.BigOps.L05_TwoSums
import Game.Levels.BigOps.L06_EmptyProd
import Game.Levels.BigOps.L07_RangeProd
import Game.Levels.BigOps.L08_Odds

World "BigOps"
Title "有限求和与乘积"
Introduction "补给站需要把各船的物资汇总。先考虑没有船和只有一艘船的情形，再看看多一艘船会如何改变总和或乘积。\n\n从空集、单点、插入和范围递推入手，最后用归纳证明前 n 个奇数的和等于 n²。"
Conclusion "补给账目核对完成。范围的递推结构把有限求和和乘积转化为归纳问题，也将用于组合计数、矩阵和有限概率。"

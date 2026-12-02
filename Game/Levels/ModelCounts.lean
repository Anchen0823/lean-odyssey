import Game.Levels.ModelCounts.L01_IndependentLabels
import Game.Levels.ModelCounts.L02_TaggedAlternatives
import Game.Levels.ModelCounts.L03_OptionalField
import Game.Levels.ModelCounts.L04_FiniteWords
import Game.Levels.ModelCounts.L05_OneMoreBit
import Game.Levels.ModelCounts.L06_RemoveOneLabel
import Game.Levels.ModelCounts.L07_DependentChoices
import Game.Levels.ModelCounts.L08_DifferentLabels
import Game.Levels.ModelCounts.L09_EncodingCapacity

World "ModelCounts"
Title "有限编码与容量"
Introduction "从标签、独立字段和变长记录计数，逐步计算无损编码需要多少可区分的码字。"
Conclusion "你已能从记录的数据类型得到计数公式，也能证明低于容量的编码必然碰撞。"

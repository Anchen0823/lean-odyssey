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
Introduction "组合迷宫的一扇门需要无损地记录所有可能的状态。设计者要确定码字数量是否足以区分不同状态。\n\n从有限类型的和、积与函数空间计数开始，逐步比较编码的容量，最后证明可逆编码所需的下界。"
Conclusion "你已经能把编码问题转化为有限集合的大小比较。容量不足时，再聪明的编码也不可能无损。"

import Game.Levels.RankNullity.L01_DimensionBalance
import Game.Levels.RankNullity.L02_RankAtMostDomain
import Game.Levels.RankNullity.L03_FullImage
import Game.Levels.RankNullity.L04_NullityZero
import Game.Levels.RankNullity.L05_RankDeficit
import Game.Levels.RankNullity.L06_EqualDimension
import Game.Levels.RankNullity.L07_InvisibleVector
import Game.Levels.RankNullity.L08_EveryInputAmbiguous
import Game.Levels.RankNullity.L09_DecoderObstruction

World "RankNullity"
Title "秩与信息损失"
Introduction "高塔的观测器把高维位置变成少量读数。两艘船可能处在不同位置，却得到完全相同的观测结果。\n\n利用秩零化度关系研究像与核的维数，构造观测不到的非零向量，最后证明某些观测无法无损解码。"
Conclusion "你已经能从维数不足推出信息损失，并用核中的向量构造具体歧义。"

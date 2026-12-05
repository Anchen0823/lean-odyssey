import Game.Levels.LinearMaps.L01_AddVectors
import Game.Levels.LinearMaps.L02_Scale
import Game.Levels.LinearMaps.L03_LinearCombination
import Game.Levels.LinearMaps.L04_ReadKernel
import Game.Levels.LinearMaps.L05_SubtractKernel
import Game.Levels.LinearMaps.L06_SameFiber
import Game.Levels.LinearMaps.L07_TrivialKernel
import Game.Levels.LinearMaps.L08_Projection

World "LinearMaps"
Title "线性映射与核"
Introduction "线性代数高塔的升降装置用向量表示位置，变换会保持加法和数乘，但可能让两个不同位置看起来一样。\n\n先计算线性组合的像，再研究核中有哪些向量，最后证明零核与单射之间的联系。"
Conclusion "高塔的变换规律已经核验。核描述了哪些输入信息被抹去；矩阵、基和秩零化度将进一步量化这一点。"

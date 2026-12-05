import Game.Levels.Bases.L01_UnitCoordinate
import Game.Levels.Bases.L02_CoordinateSum
import Game.Levels.Bases.L03_ScaledBasis
import Game.Levels.Bases.L04_Reconstruct
import Game.Levels.Bases.L05_ZeroCoordinates
import Game.Levels.Bases.L06_DetermineMap
import Game.Levels.Bases.L07_CountDimensions
import Game.Levels.Bases.L08_ChangeCoordinates
import Game.Levels.Bases.L09_IncompatibleSize

World "Bases"
Title "基、坐标与有限维数"
Introduction "高塔的不同楼层使用不同坐标系，但同一个向量并不会因为坐标改变而改变。你要核实两套记录如何互相转换。\n\n练习从基坐标重建向量，用基的像确定线性映射，再研究换基与有限维数。"
Conclusion "你能区分向量本身和它在一组基下的坐标。换基不会改变空间的维数，这为秩和信息损失提供基础。"

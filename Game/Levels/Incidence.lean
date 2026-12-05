import Game.Levels.Incidence.L01_NoIncidence
import Game.Levels.Incidence.L02_AllNeighbors
import Game.Levels.Incidence.L03_ExactlyOneNeighbor
import Game.Levels.Incidence.L04_MoreEdges
import Game.Levels.Incidence.L05_MissingEdges
import Game.Levels.Incidence.L06_IncidenceMatrix
import Game.Levels.Incidence.L07_CountBothSides
import Game.Levels.Incidence.L08_CapacityBound
import Game.Levels.Incidence.L09_OverloadedStation

World "Incidence"
Title "关联关系与双计数"
Introduction "群岛有多个补给站，每艘船都向若干站点提出需求。只知道各艘船的需求下界，能否证明某个站点一定会超载？\n\n把船和站点之间的联系写成一张有限关联表，从按行计数走到按列计数，最后将总量约束转化为存在结论。"
Conclusion "同一批联系可以从两侧分别计算。双计数不仅能证明恒等式，还能用于发现必然存在的容量冲突。"

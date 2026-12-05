import Game.Levels.FormulaSemantics.L01_ReadAtom
import Game.Levels.FormulaSemantics.L02_NegativeEvidence
import Game.Levels.FormulaSemantics.L03_ReadMixedConnectives
import Game.Levels.FormulaSemantics.L04_ConjunctionOrder
import Game.Levels.FormulaSemantics.L05_EntailmentProjection
import Game.Levels.FormulaSemantics.L06_EntailmentChain
import Game.Levels.FormulaSemantics.L07_ContradictoryPremise
import Game.Levels.FormulaSemantics.L08_LocalDependence
import Game.Levels.FormulaSemantics.L09_ExplicitCountermodel

World "FormulaSemantics"
Title "命题公式与反模型"
Introduction "航海条例越来越复杂，档案员开始用公式树记录规则。要检查一条蕴含是否可靠，必须先理解公式在不同真假赋值下的含义。\n\n从原子命题的赋值入手，逐步解释否定、合取和析取，再研究语义依赖与反模型。"
Conclusion "当蕴含不成立时，你可以提供一个具体反模型，而不只是说没有找到证明。这为验证公式变换程序打下基础。"

import Game.Levels.Congruences.L01_Residues
import Game.Levels.Congruences.L02_DiscardMultiple
import Game.Levels.Congruences.L03_ReduceModulus
import Game.Levels.Congruences.L04_PolynomialSubstitution
import Game.Levels.Congruences.L05_NonunitFactor
import Game.Levels.Congruences.L06_CancelCoprime
import Game.Levels.Congruences.L07_Compatibility
import Game.Levels.Congruences.L08_ChineseRemainder
import Game.Levels.Congruences.L09_CanonicalResidue

World "Congruences"
Title "同余算术与中国剩余定理"
Introduction "矿洞的几座计时钟周期不同，旧航图只留下了各自的余数记录。你需要判断它们能否指向同一时刻。\n\n练习化简同余式、判断共同因子能否消去，再由相容条件构造同时满足两种余数要求的解，核验范围内的唯一性。"
Conclusion "计时钟的记录已重新对齐。模运算中的消去需要额外条件；中国剩余定理则把相容的局部记录组合成整体。"

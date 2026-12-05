import Game.Levels.Interpolation.L01_UnitAtNode
import Game.Levels.Interpolation.L02_DeltaBasis
import Game.Levels.Interpolation.L03_OneObservation
import Game.Levels.Interpolation.L04_CombineSamples
import Game.Levels.Interpolation.L05_ReadBack
import Game.Levels.Interpolation.L06_DegreeBudget
import Game.Levels.Interpolation.L07_UnobservedRows
import Game.Levels.Interpolation.L08_UniqueReconstruction
import Game.Levels.Interpolation.L09_InsufficientSamples

World "Interpolation"
Title "多项式采样与重建"
Introduction "测量师留下的多项式航图只剩下一些采样值。你能否据此重建原公式？关键不仅是采样数量，还在于节点是否不同，以及多项式的次数有没有上界。\n\n用插值基构造候选多项式，验证指定采样值和唯一性，最后看看信息不足时会出现怎样的反例。"
Conclusion "你已经能分辨「有一个符合数据的公式」与「只有一个这样的公式」。次数约束和采样条件正是唯一性的来源。"

import Game.Levels.Couplings.L01_ConstantObservation
import Game.Levels.Couplings.L02_ZeroWeights
import Game.Levels.Couplings.L03_DiagonalCoupling
import Game.Levels.Couplings.L04_SwapCoupling
import Game.Levels.Couplings.L05_EventUpperBound
import Game.Levels.Couplings.L06_MismatchTriangle
import Game.Levels.Couplings.L07_CouplingBound
import Game.Levels.Couplings.L08_CouplingObstruction
import Game.Levels.Couplings.L09_SharpBinaryLaw

World "Couplings"
Title "共享抽样与耦合误差"
Introduction "两台气象模拟器给出了略有不同的概率预测。调度员希望在不逐个比较所有事件的情况下，为两套预测的差异找到一个统一上界。\n\n构造共享抽样的耦合，用样本失配率控制事件概率之差，再研究何时这个界能够取到。"
Conclusion "通过把两个分布放在同一个概率模型里，你能把分布差异转化为样本之间的比较。"

import Game.Levels.Normalization.L01_SignedLiteral
import Game.Levels.Normalization.L02_CancelTwoSigns
import Game.Levels.Normalization.L03_DeMorganShape
import Game.Levels.Normalization.L04_ComplementaryLiterals
import Game.Levels.Normalization.L05_SignedCorrectness
import Game.Levels.Normalization.L06_NoNodeGrowth
import Game.Levels.Normalization.L07_TransportWitness
import Game.Levels.Normalization.L08_ExactNodeAccount
import Game.Levels.Normalization.L09_EntailmentByRefutation

World "Normalization"
Title "证明公式规范化程序"
Introduction "档案室收到一台自动整理逻辑公式的程序。它会把否定移到原子命题附近，但改变公式外形不应改变原来的含义。\n\n对公式结构进行归纳，验证正负极性的语义保持和节点数，再通过不可满足性判断蕴涵是否成立。"
Conclusion "规范化程序的正确性不再只是几次测试的结果。你已能针对所有输入证明它保留语义，并分析输出规模。"

import Game.Levels.FiberClosure.L01_FiberWitness
import Game.Levels.FiberClosure.L02_IncludeOriginal
import Game.Levels.FiberClosure.L03_GrowInput
import Game.Levels.FiberClosure.L04_SaturateOnce
import Game.Levels.FiberClosure.L05_CombineObservations
import Game.Levels.FiberClosure.L06_PreimagesAreClosed
import Game.Levels.FiberClosure.L07_RecognizeClosed
import Game.Levels.FiberClosure.L08_IntersectionGap
import Game.Levels.FiberClosure.L09_SingletonDetection

World "FiberClosure"
Title "观测纤维与集合补全"
Introduction "绘图师只能观测到位置的某些属性。凡是观测值相同的位置，在记录中就无法区分；因此他需要把原始集合补全成整个观测类的并。\n\n练习构造纤维见证，证明补全的包含性、单调性和幂等性，再研究固定点、交集反例和单射检测。"
Conclusion "你已经能准确描述观测造成的信息损失。若补全不改变单点集合，就说明这类观测具有很强的辨识能力。"

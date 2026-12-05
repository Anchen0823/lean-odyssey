import Game.Metadata
import OdysseyProbability.Observations

open Odyssey

World "Couplings"
Level 9
Title "挑战：对任意失配率达到等号"
Introduction "工程师完成了耦合误差的上界证明，还想知道这个界是否可能进一步缩小。\n\n这是独立综合挑战。在任意合法参数 p 的两点分布中构造两个布尔观测与一个事件，同时达到失配率 p 和绝对概率差 p。"

Statement (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : ∃ (X Y : Fin 2 → Bool) (s : Finset Bool), (FiniteLaw.twoPoint p hp h1).mismatch X Y=p ∧ |(FiniteLaw.twoPoint p hp h1).observe X s-(FiniteLaw.twoPoint p hp h1).observe Y s|=p := by
  refine ⟨fun i => decide (i=0),fun _ => false,{true},?_,?_⟩
  · simp [FiniteLaw.mismatch,FiniteLaw.twoPoint]
  · simp [FiniteLaw.observe,FiniteLaw.twoPoint,abs_of_nonneg hp]

Conclusion "让两个观测只在权重为 p 的样本上不同，再选择能够区分两种输出的事件，就能取到等号。这个构造也涵盖 p=0 与 p=1，因此误差界不能普遍改小。"

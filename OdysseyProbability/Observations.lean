import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith

namespace Odyssey.FiniteLaw

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α]

/-- 在同一概率空间上通过观测函数进入输出事件的概率。 -/
noncomputable def observe (P : FiniteLaw Ω) (X : Ω → α) (s : Finset α) : ℝ :=
  ∑ i, if X i ∈ s then P.weight i else 0

/-- 用同一份随机输入运行两个观测时，输出不同的概率。 -/
noncomputable def mismatch (P : FiniteLaw Ω) (X Y : Ω → α) : ℝ :=
  ∑ i, if X i = Y i then 0 else P.weight i

end Odyssey.FiniteLaw

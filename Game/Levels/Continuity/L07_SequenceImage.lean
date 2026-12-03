import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 7
Title "把连续函数应用于收敛数列"
Introduction "用一个正半径连接函数的 ε–δ 定义和数列的 ε–N 定义。\n\n相关练习：[沿着复合逆向选择两个半径](../continuity/6)。"

Statement (f : ℝ → ℝ) (u : ℕ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  Hint "函数先提供输入半径，数列再提供从何时落入这一半径。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "给 hu 的精度是先从 hf 取出的 δ。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp hf {ε} {he}`。"
  obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp hf ε he
  Hint "数列项只要离 a 小于 {δ} 就够了。用这条半径要求选择尾部下标。输入 `obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp hu {δ} {hd}`。"
  obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp hu δ hd
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{N}, fun n hn => {near} ({tail} n hn)⟩`。"
  exact ⟨N, fun n hn => near (tail n hn)⟩

Conclusion "数列极限与连续性现在共享同一个中间误差界。"

import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 3
Title "平移保持距离"
Introduction "把平移前后的两个差化简为同一实数，沿用同一个输入半径。\n\n相关练习：[恒等函数沿用误差半径](../continuity/2)。"

Statement (c a : ℝ) : ContinuousAt (fun x : ℝ => x+c) a := by
  Hint "在输出差中消去共同的平移量 c。输入 `apply Metric.continuousAt_iff.mpr`。"
  Hint (hidden := true) "用 Real.dist_eq 展开距离，simp 可消去两个加上的 c。"
  apply Metric.continuousAt_iff.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{ε}, {he}, ?_⟩`。"
  refine ⟨ε, he, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx`。"
  intro x hx
  Hint (strict := true) "这一步可用 `Real.dist_eq`。两个实数的距离等于它们的差的绝对值。输入 `simpa [Real.dist_eq] using {hx}`。"
  simpa [Real.dist_eq] using hx

Conclusion "同时平移两个点不会改变它们的距离。"

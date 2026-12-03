import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 4
Title "删去首项"
Introduction "复用原数列的误差阈值，证明向后移动一项保持收敛。\n\n相关练习：[有限个例外不影响极限](../limits/3)。"

Statement (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 a) := by
  Hint "当 n ≥ N 时，n + 1 ≥ N 仍成立。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "用 hN (n + 1) 取得界，omega 可以补出下标关系。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu {ε} {he}`。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{N}, fun n hn => {hN} (n + 1) (by omega)⟩`。"
  exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

Conclusion "同一个阈值足以控制右移后的尾部。"

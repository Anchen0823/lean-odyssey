import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 2
Title "常数列从第零项起收敛"
Introduction "给出一个适用于所有正误差的具体下标。\n\n相关练习：[给定误差后选择下标](../limits/1)。"

Statement (a : ℝ) : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (𝓝 a) := by
  Hint "写出 ε–N 定义后，任意一项与 a 的距离都为零。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "先用 apply Metric.tendsto_atTop.mpr，然后给出见证 0。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨0, fun _ _ => by simpa using {he}⟩`。"
  exact ⟨0, fun _ _ => by simpa using he⟩

Conclusion "对常数列，起始下标可以与误差无关。"

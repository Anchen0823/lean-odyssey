import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 4
Title "绝对值函数连续"
Introduction "用绝对值的反三角不等式控制输出变化，包括 a = 0 的情形。\n\n相关练习：[平移保持距离](../continuity/3)。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => |x|) a := by
  Hint "先将两个方向的距离都写成绝对值，再比较。输入 `apply Metric.continuousAt_iff.mpr`。"
  Hint (hidden := true) "abs_abs_sub_abs_le_abs_sub 给出所需的非严格上界。"
  apply Metric.continuousAt_iff.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{ε}, {he}, ?_⟩`。"
  refine ⟨ε, he, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx`。"
  intro x hx
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Real.dist_eq] at {hx} ⊢`。"
  rw [Real.dist_eq] at hx ⊢
  Hint (strict := true) "这一步可用 `lt_of_le_of_lt`。连接一个非严格上界和一个严格上界。"
  Hint (strict := true) (hidden := true) "输入 `exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub {x} a) {hx}`。"
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x a) hx

Conclusion "跨越零点时同一个距离估计仍然有效。"

import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 6
Title "沿着复合逆向选择两个半径"
Introduction "先让外层函数给出所需精度，再让内层函数满足这一精度。\n\n相关练习：[误差放大三倍](../continuity/5)。"

Statement (f g : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) : ContinuousAt (fun x => g (f x)) a := by
  Hint "对 hg 使用 ε，得到的半径才是调用 hf 时的误差。输入 `apply Metric.continuousAt_iff.mpr`。"
  Hint (hidden := true) "用 outer (inner hx) 把两条控制联系起来。"
  apply Metric.continuousAt_iff.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨r, hr, outer⟩ := Metric.continuousAt_iff.mp hg {ε} {he}`。"
  obtain ⟨r, hr, outer⟩ := Metric.continuousAt_iff.mp hg ε he
  Hint "现在外层要求输入距离小于 {r}。在内层函数的连续性中应当传入哪个误差？输入 `obtain ⟨δ, hd, inner⟩ := Metric.continuousAt_iff.mp hf {r} {hr}`。"
  obtain ⟨δ, hd, inner⟩ := Metric.continuousAt_iff.mp hf r hr
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{δ}, {hd}, fun _ hx => {outer} ({inner} hx)⟩`。"
  exact ⟨δ, hd, fun _ hx => outer (inner hx)⟩

Conclusion "复合中的数据从内向外流动，误差要求从外向内传递。"

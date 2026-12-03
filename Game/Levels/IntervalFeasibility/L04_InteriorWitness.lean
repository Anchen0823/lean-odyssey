import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 4
Title "用中点解决严格约束"
Introduction "给定 a<b，构造满足 a<x<b 的见证，并证明这个见证到两端距离相同。\n\n相关练习：[闭区间何时有解](../intervalfeasibility/3)。"

Statement (a b : ℝ) (h : a<b) : ∃ x, a<x ∧ x<b ∧ x-a=b-x := by
  Hint "两个端点的中点与它们都保持正间距。输入 `refine ⟨(a+b)/2,?_,?_,?_⟩ <;> linarith`。"
  Hint (hidden := true) "把中点写成平均值或从左端走一半。"
  refine ⟨(a+b)/2,?_,?_,?_⟩ <;> linarith

Conclusion "实数的稠密性为严格约束提供内部见证。"

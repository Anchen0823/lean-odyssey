import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 7
Title "同时容忍的最大误差"
Introduction "在区间 [a,b] 中选择一个中心，使左右两边都至少保留 r 的余量。消去中心变量。\n\n相关练习：[消去一个变量的四条约束](../intervalfeasibility/6)。"

Statement (a b r : ℝ) : (∃ x : ℝ, a+r≤x ∧ x+r≤b) ↔ 2*r≤b-a := by
  Hint "要求的两份相同余量要同时装进整个区间。输入 `constructor`。"
  Hint (hidden := true) "用中点可以对称地满足两边。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨x,h,k⟩`。"
    rintro ⟨x,h,k⟩
    Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith`。"
    linarith
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro budget`。"
    intro budget
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨(a+b)/2,by linarith,by linarith⟩`。"
    exact ⟨(a+b)/2,by linarith,by linarith⟩

Conclusion "这为区间选择的抗扰动能力给出了精确限制。"

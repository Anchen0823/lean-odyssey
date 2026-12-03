import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 5
Title "把两段预算化成区间"
Introduction "在总预算 T 下，两项的下界分别是 a、b。消去第一项支出，求可行的充要条件。\n\n相关练习：[用中点解决严格约束](../intervalfeasibility/4)。"

Statement (T a b : ℝ) : (∃ x : ℝ, a≤x ∧ b≤T-x) ↔ a+b≤T := by
  Hint "把第二项的下界转成第一项的上界。输入 `constructor`。"
  Hint (hidden := true) "总预算足够时可以先满足某一项的最低要求。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨x,h,k⟩`。"
    rintro ⟨x,h,k⟩
    Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith`。"
    linarith
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro enough`。"
    intro enough
    Hint (strict := true) "这一步可用 `le_rfl`。每个数都小于或等于自身。输入 `exact ⟨a,le_rfl,by linarith⟩`。"
    exact ⟨a,le_rfl,by linarith⟩

Conclusion "变量可以消去，只留下参数之间的限制。"

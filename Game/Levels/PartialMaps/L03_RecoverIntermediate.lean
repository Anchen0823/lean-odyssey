import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 3
Title "从成功终值找回中间状态"
Introduction "证明部分函数复合返回 z 当且仅当存在一个中间值 y，使两次调用依次成功。\n\n相关练习：[传递两个成功证据](../partialmaps/2)。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (z : γ) : (f x).bind g=some z ↔ ∃ y, f x=some y ∧ g y=some z := by
  Hint "对第一阶段的结果分情况。输入 `cases h : f x`。"
  Hint (hidden := true) "成功的中间值在 some 分支中作为局部对象可见。"
  cases h : f x with
  | none =>
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
    simp
  | some y =>
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
    simp

Conclusion "复合成功时可恢复一条中间轨迹，无需逆转第二个函数。"

/-- 两段计算最终成功等价于存在成功的中间见证。 -/
theorem OdysseyPartial.trace {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (z : γ) : (f x).bind g=some z ↔ ∃ y, f x=some y ∧ g y=some z :=
  MyGame.PartialMaps.level3 f g x z

/-- 两段计算最终成功等价于存在成功的中间见证。 -/
TheoremDoc OdysseyPartial.trace as "OdysseyPartial.trace" in "程序与部分函数"
NewTheorem OdysseyPartial.trace

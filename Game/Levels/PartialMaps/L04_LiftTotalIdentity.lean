import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 4
Title "总函数作为部分函数的单位"
Introduction "用 some 把恒等函数视为总能成功的部分函数，验证它在组合的前后两侧都是单位。\n\n相关练习：[从成功终值找回中间状态](../partialmaps/3)。"

Statement {α β : Type*} (f : α → Option β) (x : α) : (some x).bind f=f x ∧ (f x).bind some=f x := by
  Hint "左侧的成功包装直接传入 x。输入 `constructor`。"
  Hint (hidden := true) "右侧把一次实际返回的值重新包装回去。"
  constructor
  ·
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  ·
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases f x <;> rfl`。"
    cases f x <;> rfl

Conclusion "这提供了在一个部分计算序列中插入空操作的条件。"

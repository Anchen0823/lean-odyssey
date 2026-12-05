import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 5
Title "重新加括号不改变执行"
Introduction "系统由三个阶段 f、g、h 组成。工程师想将其中两段打包成子程序，但要求实际执行顺序与所有返回结果保持不变。\n\n两种写法只改变 `bind` 的括号位置，f、g、h 的先后顺序没有变化。比较第一阶段失败和成功时的定义展开。"

Statement {α β γ δ : Type*} (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) (x : α) : ((f x).bind g).bind h=(f x).bind (fun y => (g y).bind h) := by
  Hint "按 f x 的结果分类。失败时两侧都停止；成功时两侧都继续相同的 g、h。"
  Hint (hidden := true) "`cases f x <;> rfl`。"
  cases f x <;> rfl

Conclusion "Option 组合满足结合律，因此可以重新划分子程序边界。结合律允许改变分组，却没有允许交换阶段的执行顺序。"

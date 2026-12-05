import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 5
Title "重新加括号不改变执行"
Introduction "三个部分阶段按相同顺序执行，证明改变括号不影响返回值。\n\n相关练习：[总函数作为部分函数的单位](../partialmaps/4)。"

Statement {α β γ δ : Type*} (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) (x : α) : ((f x).bind g).bind h=(f x).bind (fun y => (g y).bind h) := by
  Hint "只需检查第一阶段失败与成功两条路径。输入 `cases f x <;> rfl`。"
  Hint (hidden := true) "保留同样的执行顺序。"
  cases f x <;> rfl

Conclusion "可以将连续阶段打包成子程序并保持输入输出行为。"

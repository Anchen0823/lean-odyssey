import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 3
Title "从成功终值找回中间状态"
Introduction "档案员只保存了组合计算成功返回 z 的证明，却没有保留中间状态。他希望从最终成功证据中恢复一条完整轨迹。\n\n目标是双向等价：复合成功当且仅当存在某个 y，使第一阶段返回 y、第二阶段返回 z。对第一阶段的实际返回值分类即可。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (z : γ) : (f x).bind g=some z ↔ ∃ y, f x=some y ∧ g y=some z := by
  Hint "用 `cases h : f x with` 分析 none 与 some y。"
  Hint (hidden := true) "在两支分别用 `simp`，检查成功分支如何提供中间值。"
  cases h : f x with
  | none => simp
  | some y => simp

Conclusion "成功的复合调用必然经过一个成功的中间状态。提取这条轨迹不需要让第二个函数具有逆函数。"

/-- 两段计算最终成功等价于存在成功的中间见证。 -/
theorem OdysseyPartial.trace {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (z : γ) : (f x).bind g=some z ↔ ∃ y, f x=some y ∧ g y=some z :=
  MyGame.PartialMaps.level3 f g x z

/-- 两段计算最终成功等价于存在成功的中间见证。 -/
TheoremDoc OdysseyPartial.trace as "OdysseyPartial.trace" in "程序与部分函数"
NewTheorem OdysseyPartial.trace

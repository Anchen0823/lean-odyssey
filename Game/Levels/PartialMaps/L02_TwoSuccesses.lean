import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 2
Title "传递两个成功证据"
Introduction "两段部分函数各有实际成功输出时，证明组合运行得到指定终值。\n\n相关练习：[失败后不执行下一步](../partialmaps/1)。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (y : β) (z : γ) (h : f x=some y) (k : g y=some z) : (f x).bind g=some z := by
  Hint "成功分支会把 y 传给 g。输入 `rw [h]`。"
  Hint (hidden := true) "先改写第一步，再用第二个等式。"
  rw [h]
  Hint (strict := true) "对照左栏与目标。`k` 的类型正好是要交出的结论。输入 `exact k`。"
  exact k

Conclusion "这两条证据构成一次完整的成功运行记录。"

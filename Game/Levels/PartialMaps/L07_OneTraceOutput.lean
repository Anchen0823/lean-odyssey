import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 7
Title "同一输入不可能有两个成功终值"
Introduction "对同一份部分计算比较两条成功运行证据，证明它们给出的终值相同。\n\n相关练习：[恢复成功域的充要条件](../partialmaps/6)。"

Statement {α β : Type*} (f : α → Option β) (x : α) (u v : β) (hu : f x=some u) (hv : f x=some v) : u=v := by
  Hint "把两条关于 f x 的等式连接起来。输入 `exact Option.some.inj (hu.symm.trans hv)`。"
  Hint (hidden := true) "some 是单射。"
  exact Option.some.inj (hu.symm.trans hv)

Conclusion "部分性允许没有结果，但不允许同一输入得到两个不同结果。"

/-- 同一个部分函数在固定输入上的成功输出唯一。 -/
theorem OdysseyPartial.unique {α β : Type*} (f : α → Option β) (x : α) (u v : β) (hu : f x=some u) (hv : f x=some v) : u=v :=
  MyGame.PartialMaps.level7 f x u v hu hv

/-- 同一个部分函数在固定输入上的成功输出唯一。 -/
TheoremDoc OdysseyPartial.unique as "OdysseyPartial.unique" in "程序与部分函数"

/-- 相等的成功结果包含同一个值。 -/
TheoremDoc Option.some.inj as "Option.some.inj" in "程序与部分函数"
NewTheorem OdysseyPartial.unique Option.some.inj

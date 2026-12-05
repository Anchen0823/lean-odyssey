import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 7
Title "同一输入不可能有两个成功终值"
Introduction "两份运输日志都声称来自同一个输入 x、同一个确定的函数 f，但分别记录成功返回 u 与 v。档案员需要核验它们是否可能不同。\n\n将两条等式连接成 `some u = some v`，再利用 Option 的 some 构造子具有单射性的性质。"

Statement {α β : Type*} (f : α → Option β) (x : α) (u v : β) (hu : f x=some u) (hv : f x=some v) : u=v := by
  Hint "先用 `hu.symm.trans hv` 得到两个 some 值相等。"
  Hint (hidden := true) "`exact Option.some.inj (hu.symm.trans hv)`。"
  exact Option.some.inj (hu.symm.trans hv)

Conclusion "部分函数可以返回失败，却不能在相同输入下同时返回两个不同的成功值。这个唯一性来自确定性函数的返回结构。"

/-- 同一个部分函数在固定输入上的成功输出唯一。 -/
theorem OdysseyPartial.unique {α β : Type*} (f : α → Option β) (x : α) (u v : β) (hu : f x=some u) (hv : f x=some v) : u=v :=
  MyGame.PartialMaps.level7 f x u v hu hv

/-- 同一个部分函数在固定输入上的成功输出唯一。 -/
TheoremDoc OdysseyPartial.unique as "OdysseyPartial.unique" in "程序与部分函数"

/-- 相等的成功结果包含同一个值。 -/
TheoremDoc Option.some.inj as "Option.some.inj" in "程序与部分函数"
NewTheorem OdysseyPartial.unique Option.some.inj

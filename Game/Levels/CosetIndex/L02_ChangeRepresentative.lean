import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 2
Title "改变代表元而保持左陪集"
Introduction "档案员已经记录了代表元 x，后来又在它的右侧乘上一个属于 H 的元素 h。他想判断这是否真的改变了记录的左陪集。\n\n根据上一关的判据，需要检查 x⁻¹*(x*h) 是否属于 H。借助群的逆元与结合律，这个相对元素可以化简为 h。"

Statement {G : Type*} [Group G] (H : Subgroup G) (x h : G) (mem : h ∈ H) : (x : G ⧸ H)=((x*h : G) : G ⧸ H) := by
  Hint "用 `apply QuotientGroup.eq.mpr`，将陪集等式转为子群成员目标。"
  Hint (hidden := true) "`simpa using mem`。"
  apply QuotientGroup.eq.mpr
  simpa using mem

Conclusion "在代表元右侧乘上子群元素，不会改变它所代表的左陪集。这解释了为什么同一个陪集可以拥有许多不同代表元。"

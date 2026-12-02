import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 2
Title "改变代表元而保持左陪集"
Introduction "将 x 在右边乘以 H 中的元素 h，验证所得元素仍代表原陪集。"

Statement {G : Type*} [Group G] (H : Subgroup G) (x h : G) (mem : h ∈ H) : (x : G ⧸ H)=((x*h : G) : G ⧸ H) := by
  Hint "把陪集等式化为相对位移落在子群中。"
  Hint (hidden := true) "x⁻¹*(x*h) 可消成 h。"
  apply QuotientGroup.eq.mpr
  simpa using mem

Conclusion "这解释了为什么许多代表元可以描述同一状态。"

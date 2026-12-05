import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 8
Title "挑战：平凡核推出单射"
Introduction "只知道核中元素都等于单位元。独立恢复任意一对等像输入的相等性。\n\n任意两项只要像相同就要证明它们相等，题面提供的是对核的约束。 需要回看相关练习时，可打开[复合同态的核](../groupmaps/7)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (hker : ∀ k ∈ f.ker, k = 1) : Function.Injective f := by
  intro x y hxy
  have member : x / y ∈ f.ker := f.div_mem_ker_iff.mpr hxy
  exact div_eq_one.mp (hker _ member)

Conclusion "等像输入的商在核中，平凡核迫使相应的商等于单位元。"

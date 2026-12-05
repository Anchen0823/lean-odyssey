import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 8
Title "挑战：平凡核推出单射"
Introduction "守门人升级了转换器，并保证只有源群的单位元会被映为单位元。他希望确认转换器不会把两个不同操作混为一谈。\n\n这是独立挑战。已知核中所有元素都等于 1，请证明 f 是单射。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (hker : ∀ k ∈ f.ker, k = 1) : Function.Injective f := by
  intro x y hxy
  have member : x / y ∈ f.ker := f.div_mem_ker_iff.mpr hxy
  exact div_eq_one.mp (hker _ member)

Conclusion "等像意味着两个输入的商属于核。平凡核迫使这个商为 1，因而两个输入相等。平凡核正是群同态的单射判据。"

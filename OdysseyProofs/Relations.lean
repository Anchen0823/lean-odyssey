import Mathlib.Logic.Function.Basic

namespace OdysseyTest.Relations

/-- 每个元素与自身相关 -/
theorem reflexive (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x : α) : R x x := by
  rcases hR with ⟨hr, _, _⟩
  exact hr x

/-- 两条关系指向同一端 -/
theorem commonEnd (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y z : α) (hxy : R x y) (hzy : R z y) : R x z := by
  rcases hR with ⟨_, hs, ht⟩
  exact ht hxy (hs hzy)

/-- 由函数值划分类别 -/
theorem sameValue (f : Nat → Int) : Equivalence (fun x y => f x = f y) := by
  exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

/-- 同时满足两种等价关系 -/
theorem both (α : Type) (R S : α → α → Prop) (hr : Equivalence R) (hs : Equivalence S) : Equivalence (fun x y => R x y ∧ S x y) := by
  refine ⟨fun x => ⟨hr.refl x, hs.refl x⟩, ?_, ?_⟩
  · rintro _ _ ⟨a,b⟩
    exact ⟨hr.symm a, hs.symm b⟩
  · rintro _ _ _ ⟨a,b⟩ ⟨c,d⟩
    exact ⟨hr.trans a c, hs.trans b d⟩

/-- 沿函数拉回关系 -/
theorem pullback (α β : Type) (f : α → β) (R : β → β → Prop) (hR : Equivalence R) : Equivalence (fun x y => R (f x) (f y)) := by
  exact ⟨fun x => hR.refl (f x), fun h => hR.symm h, fun h k => hR.trans h k⟩

/-- 怎样判定同一个类 -/
theorem sameClass (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y : α) : R x y ↔ ∀ z, R x z ↔ R y z := by
  constructor
  · intro e z
    exact ⟨fun k => hR.trans (hR.symm e) k, fun k => hR.trans e k⟩
  · intro classes
    exact hR.symm ((classes x).mp (hR.refl x))

/-- 后继运算能否作用在余数类上 -/
theorem residueMap (x y : Nat) (h : x % 2 = y % 2) : (x + 1) % 2 = (y + 1) % 2 := by
  omega

/-- 挑战：类相同就相等吗 -/
theorem notIdentity  : ¬ (∀ x y : Nat, x % 2 = y % 2 → x = y) := by
  intro h
  exact (by decide : (1 : Nat) ≠ 3) (h 1 3 rfl)

end OdysseyTest.Relations

import Mathlib.Logic.Function.Basic

namespace OdysseyTest.Functions

/-- 在一点计算复合 -/
theorem compose (f g : Nat → Nat) (n : Nat) : (g ∘ f) n = g (f n) := by
  exact Function.comp_apply

/-- 使用单射条件 -/
theorem inject (f : Nat → Nat) (hf : Function.Injective f) (x y : Nat) (h : f x = f y) : x = y := by
  apply hf
  assumption

/-- 单射的复合 -/
theorem injComp (f g : Nat → Nat) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  exact hg.comp hf

/-- 为给定的值找原像 -/
theorem surj (f : Nat → Nat) (hf : Function.Surjective f) (y : Nat) : ∃ x, f x = y := by
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, hx⟩

/-- 为复合寻找原像 -/
theorem surjComp (f g : Nat → Nat) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  exact hg.comp hf

/-- 左逆推出单射 -/
theorem leftInv (f g : Nat → Nat) (h : ∀ x, g (f x) = x) : Function.Injective f := by
  exact Function.LeftInverse.injective h

/-- 右逆推出满射 -/
theorem rightInv (f g : Nat → Nat) (h : ∀ y, f (g y) = y) : Function.Surjective f := by
  exact Function.RightInverse.surjective h

/-- 把两种性质配对 -/
theorem biject (f : Nat → Nat) (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Function.Bijective f := by
  constructor <;> assumption

end OdysseyTest.Functions

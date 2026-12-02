import Mathlib.Logic.Equiv.Set

namespace OdysseyTest.Bijections

/-- 用逆映射识别输入 -/
theorem readInverse {α β : Type*} (e : α ≃ β) (x : α) (y : β) : e x = y ↔ x=e.symm y := by
  exact e.eq_symm_apply.symm

/-- 用两个方向构造等价 -/
theorem buildEquivalence {α β : Type*} (f : α → β) (g : β → α) (left : Function.LeftInverse g f) (right : Function.RightInverse g f) : ∃ e : α ≃ β, ∀ x, e x = f x := by
  exact ⟨Equiv.ofBijective f ⟨left.injective,right.surjective⟩,fun _ => rfl⟩

/-- 从双射恢复唯一输入 -/
theorem uniquePreimage {α β : Type*} (e : α ≃ β) (y : β) : ∃! x : α, e x=y := by
  exact ⟨e.symm y,e.apply_symm_apply y,fun x hx => e.eq_symm_apply.mpr hx⟩

/-- 独立改变两坐标 -/
theorem productBijection {α β γ δ : Type*} (e : α ≃ β) (d : γ ≃ δ) : Function.Bijective (fun p : α × γ => (e p.1,d p.2)) := by
  constructor
  · intro p q h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (d.injective (congrArg Prod.snd h))
  · rintro ⟨u,v⟩
    exact ⟨(e.symm u,d.symm v),by simp⟩

/-- 沿等价替换函数的定义域 -/
theorem changeDomain {α β γ : Type*} (e : α ≃ β) : ∃ h : (α → γ) ≃ (β → γ), ∀ (f : α → γ) (x : α), h f (e x)=f x := by
  let forward (f : α → γ) (y : β) := f (e.symm y)
  let back (g : β → γ) (x : α) := g (e x)
  refine ⟨⟨forward,back,?_,?_⟩,?_⟩
  · intro f
    funext x
    simp [forward,back]
  · intro g
    funext y
    simp [forward,back]
  · intro f x
    simp [forward]

/-- 自反变换给出置换 -/
theorem selfInverse {α : Type*} (f : α → α) (h : Function.Involutive f) : ∃ e : α ≃ α, ∀ x, e x=f x ∧ e.symm x=f x := by
  let e : α ≃ α := ⟨f,f,fun x => h x,fun x => h x⟩
  exact ⟨e,fun _ => ⟨rfl,rfl⟩⟩

/-- 单射给出与值域的等价 -/
theorem equivalentRange {α β : Type*} (f : α → β) (h : Function.Injective f) : ∃ e : α ≃ Set.range f, ∀ x, (e x).1=f x := by
  let g : α → Set.range f := fun x => ⟨f x,⟨x,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      exact h (congrArg Subtype.val eq)
    · rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩
  exact ⟨Equiv.ofBijective g bij,fun _ => rfl⟩

/-- 挑战：给无限旅馆增加一名住客 -/
theorem hilbertHotel : ∃ e : Option ℕ ≃ ℕ, e none=0 ∧ ∀ n, e (some n)=n+1 := by
  let e : Option ℕ ≃ ℕ := {
    toFun := fun guest => Option.elim guest 0 Nat.succ
    invFun := fun n => Nat.rec none (fun k _ => some k) n
    left_inv := by intro x; cases x <;> rfl
    right_inv := by intro n; cases n <;> rfl }
  exact ⟨e,rfl,fun _ => rfl⟩

/-- 挑战：集合幂集不能被底集列尽 -/
theorem cantorDiagonal {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro allSets
  obtain ⟨a,h⟩ := allSets {x | x ∉ f x}
  have contrary : (a ∈ f a) = (a ∉ f a) := congrArg (fun s : Set α => a ∈ s) h
  have impossible : a ∉ f a := fun member => (Eq.mp contrary member) member
  exact impossible (Eq.mpr contrary impossible)

end OdysseyTest.Bijections

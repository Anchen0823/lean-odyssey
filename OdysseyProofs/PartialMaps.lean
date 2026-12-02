import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

namespace OdysseyTest.PartialMaps

/-- 失败后不执行下一步 -/
theorem stopAtFailure {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (fail : f x=none) : (f x).bind g=none := by
  simp [fail]

/-- 传递两个成功证据 -/
theorem twoSuccesses {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (y : β) (z : γ) (h : f x=some y) (k : g y=some z) : (f x).bind g=some z := by
  simp [h,k]

/-- 从成功终值找回中间状态 -/
theorem recoverIntermediate {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (z : γ) : (f x).bind g=some z ↔ ∃ y, f x=some y ∧ g y=some z := by
  constructor
  · intro ok
    cases h : f x with
    | none => simp [h] at ok
    | some y => exact ⟨y,rfl,by simpa [h] using ok⟩
  · rintro ⟨y,h,k⟩
    simpa [h] using k

/-- 总函数作为部分函数的单位 -/
theorem liftTotalIdentity {α β : Type*} (f : α → Option β) (x : α) : (some x).bind f=f x ∧ (f x).bind some=f x := by
  cases h : f x <;> simp [h]

/-- 重新加括号不改变执行 -/
theorem regroupPipeline {α β γ δ : Type*} (f : α → Option β) (g : β → Option γ) (h : γ → Option δ) (x : α) : ((f x).bind g).bind h=(f x).bind (fun y => (g y).bind h) := by
  simp [Option.bind_assoc]

/-- 恢复成功域的充要条件 -/
theorem whereDefined {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) : (∃ z, (f x).bind g=some z) ↔ ∃ y, f x=some y ∧ ∃ z, g y=some z := by
  cases e : f x with
  | none => simp
  | some y => simp

/-- 同一输入不可能有两个成功终值 -/
theorem oneTraceOutput {α β : Type*} (f : α → Option β) (x : α) (u v : β) (hu : f x=some u) (hv : f x=some v) : u=v := by
  rw [hu] at hv
  exact Option.some.inj hv

/-- 挑战：交换阶段会改变结果 -/
theorem orderChangesBehavior : ∃ (f g : Bool → Option Bool) (x : Bool), (∃ z, (f x).bind g=some z) ∧ (g x).bind f=none ∧ (∃ y, f y ≠ none) ∧ ∃ y, g y ≠ none := by
  refine ⟨fun b => if b then some false else none,fun _ => some false,true,?_,?_,?_,?_⟩
  · exact ⟨false,rfl⟩
  · rfl
  · exact ⟨true,by decide⟩
  · exact ⟨false,by decide⟩

/-- 挑战：在成功域上验证双向恢复 -/
theorem partialRoundTrip {α β : Type*} (enc : α → Option β) (dec : β → Option α) (back : ∀ a b, enc a=some b → dec b=some a) (round : ∀ a b, dec b=some a → enc a=some b) : (∀ a b, enc a=some b ↔ dec b=some a) ∧ ∀ x y b, enc x=some b → enc y=some b → x=y := by
  constructor
  · intro a b
    constructor <;> first | exact back a b | exact round a b
  · intro x y b hx hy
    exact Option.some.inj ((back x b hx).symm.trans (back y b hy))

end OdysseyTest.PartialMaps

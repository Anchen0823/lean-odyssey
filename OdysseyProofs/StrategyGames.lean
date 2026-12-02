import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

namespace OdysseyTest.StrategyGames

/-- 检查两种可能应答 -/
theorem checkBothReplies (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  constructor
  · intro every
    constructor
    · exact every false
    · exact every true
  · intro pair b
    cases b with
    | false => exact pair.1
    | true => exact pair.2

/-- 按观测选择不同的见证 -/
theorem chooseByObservation {Y : Type*} (R : Bool → Y → Prop) (f : ∃ y, R false y) (t : ∃ y, R true y) : ∃ strategy : Bool → Y, ∀ b, R b (strategy b) := by
  rcases f with ⟨x,hx⟩
  rcases t with ⟨y,hy⟩
  exact ⟨fun b => Bool.rec x y b,fun b => Bool.rec hx hy b⟩

/-- 预先承诺的行动 -/
theorem commitBeforeSeeing {Y : Type*} (R : Bool → Y → Prop) (u : Y) (h : ∀ b, R b u) : ∃ g : Bool → Y, (∀ b, R b (g b)) ∧ g false=g true := by
  refine ⟨fun _ => u,?_,?_⟩
  · intro b
    exact h b
  · rfl

/-- 只能在观测之后获胜 -/
theorem adaptiveOnly : (∃ g : Bool → Bool, ∀ b, g b=b) ∧ ¬ ∃ y : Bool, ∀ b, y=b := by
  constructor
  · exact ⟨fun b => b,fun _ => rfl⟩
  · rintro ⟨b,all⟩
    cases b
    · exact Bool.false_ne_true (all true)
    · exact Bool.false_ne_true (all false).symm

/-- 为失败的一行找到反应 -/
theorem refuteOneRow (row : Bool → Bool) (h : ¬ ∀ b, row b=true) : ∃ b, row b=false := by
  by_cases a : row false=false
  · exact ⟨false,a⟩
  · by_cases c : row true=false
    · exact ⟨true,c⟩
    · apply False.elim
      apply h
      intro b
      cases b <;> simp_all

/-- 两种对抗证书互斥 -/
theorem conflictingCertificates {A B : Type*} (win : A → B → Prop) (first : ∃ a, ∀ b, win a b) : ¬ ∃ reply : A → B, ∀ a, ¬ win a (reply a) := by
  rintro ⟨reply,refute⟩
  obtain ⟨a,h⟩ := first
  apply refute a
  exact h (reply a)

/-- 从各行的反应组装对手策略 -/
theorem packCounterstrategy (pay : Bool → Bool → Bool) (h : ∀ a, ∃ b, pay a b=false) : ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  obtain ⟨b,hb⟩ := h false
  obtain ⟨c,hc⟩ := h true
  refine ⟨fun a => if a then c else b,?_⟩
  intro a
  cases a <;> assumption

/-- 挑战：同时赢两张收益表 -/
theorem parallelBoards (p q : Bool → Bool → Prop) : (∃ ab : Bool × Bool, ∀ cd : Bool × Bool, p ab.1 cd.1 ∧ q ab.2 cd.2) ↔ (∃ a, ∀ c, p a c) ∧ ∃ b, ∀ d, q b d := by
  constructor
  · rintro ⟨ab,won⟩
    exact ⟨⟨ab.1,fun c => (won (c,true)).1⟩,⟨ab.2,fun d => (won (true,d)).2⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨(a,b),?_⟩
    rintro ⟨c,d⟩
    exact ⟨ha c,hb d⟩

/-- 挑战：为任意两回合布尔对局给出胜方证书 -/
theorem finiteDeterminacy (pay : Bool → Bool → Bool) : (∃ a, ∀ b, pay a b=true) ∨ ∃ reply : Bool → Bool, ∀ a, pay a (reply a)=false := by
  by_cases f : ∀ b, pay false b=true
  · exact Or.inl ⟨false,f⟩
  · by_cases t : ∀ b, pay true b=true
    · exact Or.inl ⟨true,t⟩
    · exact Or.inr (chooseByObservation (fun a b => pay a b=false) (refuteOneRow _ f) (refuteOneRow _ t))

end OdysseyTest.StrategyGames

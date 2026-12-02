import OdysseyLogic

open OdysseyLogic

namespace OdysseyTest.Normalization

/-- 给原子附加否定标记 -/
theorem signedLiteral (i : ℕ) (v : ℕ → Bool) : ((Formula.atom i).normalize true).eval v = !(v i) := by
  simp [Formula.normalize,Normal.eval]

/-- 两次翻转标记 -/
theorem cancelTwoSigns (p : Formula) (sign : Bool) : (Formula.neg (.neg p)).normalize sign=p.normalize sign := by
  simp [Formula.normalize]

/-- 读出嵌套德摩根变换的树形 -/
theorem deMorganShape (p q r : Formula) : (Formula.either p (.both q r)).normalize true = Normal.both (p.normalize true) (.either (q.normalize true) (r.normalize true)) := by
  simp [Formula.normalize]

/-- 互补文字无法同时满足 -/
theorem complementaryLiterals (v : ℕ → Bool) (i : ℕ) : (Normal.both (.literal i false) (.literal i true)).eval v=false := by
  simp [Normal.eval]

/-- 对两种标记同时证明语义保持 -/
theorem signedCorrectness (p : Formula) (v : ℕ → Bool) (sign : Bool) : (p.normalize sign).eval v = (if sign then !(p.eval v) else p.eval v) := by
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => cases sign <;> cases h : p.eval v <;> simp [Formula.normalize,Formula.eval,ih,h]
  | both p q ih jh => cases sign <;> cases a : p.eval v <;> cases b : q.eval v <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,a,b]
  | either p q ih jh => cases sign <;> cases a : p.eval v <;> cases b : q.eval v <;> simp [Formula.normalize,Normal.eval,Formula.eval,ih,jh,a,b]

/-- 规范化不会增大树 -/
theorem noNodeGrowth (p : Formula) (sign : Bool) : (p.normalize sign).nodes ≤ p.nodes := by
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => exact Nat.le.step (ih (!sign))
  | both p q ih jh => cases sign <;> exact Nat.succ_le_succ (Nat.add_le_add (ih _) (jh _))
  | either p q ih jh => cases sign <;> exact Nat.succ_le_succ (Nat.add_le_add (ih _) (jh _))

/-- 迁移一个满足赋值 -/
theorem transportWitness (p q : Formula) (v : ℕ → Bool) (hp : p.eval v=true) (hq : q.eval v=false) : (Normal.both (p.normalize false) (q.normalize true)).eval v=true := by
  change ((p.normalize false).eval v && (q.normalize true).eval v)=true
  rw [signedCorrectness,signedCorrectness,hp,hq]
  rfl

/-- 挑战：精确说明哪些节点被消去 -/
theorem exactNodeAccount (p : Formula) (sign : Bool) : (p.normalize sign).nodes+p.negations=p.nodes := by
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => simpa [Formula.normalize,Formula.nodes,Formula.negations,Nat.add_assoc] using congrArg Nat.succ (ih (!sign))
  | both p q ih jh =>
    have a := ih false
    have b := jh false
    have c := ih true
    have d := jh true
    cases sign <;> simp only [Formula.normalize,Formula.nodes,Formula.negations,Normal.nodes] <;> omega
  | either p q ih jh =>
    have a := ih false
    have b := jh false
    have c := ih true
    have d := jh true
    cases sign <;> simp only [Formula.normalize,Formula.nodes,Formula.negations,Normal.nodes] <;> omega

/-- 挑战：把蕴涵化为不可满足性 -/
theorem entailmentByRefutation (p q : Formula) : Entails p q ↔ ∀ v, (Normal.both (p.normalize false) (q.normalize true)).eval v=false := by
  constructor
  · intro all v
    have holds := all v
    cases hp : p.eval v <;> cases hq : q.eval v <;> simp_all [Normal.eval,signedCorrectness]
  · intro none v hp
    cases hq : q.eval v
    · have fail := none v
      simp [Normal.eval,signedCorrectness,hp,hq] at fail
    · rfl

end OdysseyTest.Normalization

import OdysseyLogic

open OdysseyLogic

namespace OdysseyTest.FormulaSemantics

/-- 从赋值表读取原子 -/
theorem readAtom (v : ℕ → Bool) (i : ℕ) (on : v i=true) : (Formula.atom i).eval v=true := by
  simpa [Formula.eval] using on

/-- 用假值解释否定 -/
theorem negativeEvidence (v : ℕ → Bool) (p : Formula) : (Formula.neg p).eval v=true ↔ p.eval v=false := by
  simp [Formula.eval]

/-- 从混合联结词恢复子证据 -/
theorem readMixedConnectives (v : ℕ → Bool) (p q r : Formula) (hq : q.eval v=false) (h : (Formula.both (.either p q) r).eval v=true) : p.eval v=true ∧ r.eval v=true := by
  change (p.eval v || q.eval v) && r.eval v = true at h
  rw [hq] at h
  simpa using h

/-- 合取顺序与真值无关 -/
theorem conjunctionOrder (p q : Formula) (v : ℕ → Bool) : (Formula.both p q).eval v=(Formula.both q p).eval v := by
  cases h : p.eval v <;> simp [Formula.eval,h]

/-- 从合取消去一条约束 -/
theorem entailmentProjection (p q : Formula) : Entails (.both p q) p := by
  intro v h
  change (p.eval v && q.eval v)=true at h
  simp at h
  exact h.1

/-- 组合两份蕴涵证书 -/
theorem entailmentChain (p q r : Formula) (first : Entails p q) (next : Entails q r) : Entails p r := by
  exact fun v hp => next v (first v hp)

/-- 矛盾前提的模型 -/
theorem contradictoryPremise (p : Formula) (v : ℕ → Bool) : (Formula.both p (.neg p)).eval v=false := by
  simp [Formula.eval]

/-- 挑战：求值只依赖出现过的变量 -/
theorem localDependence (p : Formula) (v w : ℕ → Bool) (agree : ∀ i, p.occurs i → v i=w i) : p.eval v=p.eval w := by
  induction p with
  | atom i => exact agree i rfl
  | neg p ih => simp only [Formula.eval,ih agree]
  | both p q ih jh => simp only [Formula.eval,ih (fun i hi => agree i (Or.inl hi)),jh (fun i hi => agree i (Or.inr hi))]
  | either p q ih jh => simp only [Formula.eval,ih (fun i hi => agree i (Or.inl hi)),jh (fun i hi => agree i (Or.inr hi))]

/-- 挑战：为无效推理构造赋值 -/
theorem explicitCountermodel : ¬ Entails (.either (.atom 0) (.atom 1)) (.atom 0) := by
  intro claim
  have impossible : false=true := claim (fun n => decide (n ≠ 0)) (by decide)
  cases impossible

end OdysseyTest.FormulaSemantics

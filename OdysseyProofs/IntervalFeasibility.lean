import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OdysseyTest.IntervalFeasibility

/-- 合并两个下界 -/
theorem lowerEnvelope (a b x : ℝ) : (a ≤ x ∧ b ≤ x) ↔ max a b ≤ x := by
  constructor
  · rintro ⟨ha,hb⟩
    exact max_le ha hb
  · exact fun h => ⟨le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h⟩

/-- 同时满足两个上界 -/
theorem upperEnvelope (x u v : ℝ) : (x<u ∧ x<v) ↔ x<min u v := by
  constructor
  · exact fun h => lt_min h.1 h.2
  · exact fun h => ⟨lt_of_lt_of_le h (min_le_left _ _),lt_of_lt_of_le h (min_le_right _ _)⟩

/-- 闭区间何时有解 -/
theorem closedIntervalFeasible (a b : ℝ) : (∃ x : ℝ, a≤x ∧ x≤b) ↔ a≤b := by
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro ordered
    exact ⟨b,ordered,le_rfl⟩

/-- 用中点解决严格约束 -/
theorem interiorWitness (a b : ℝ) (h : a<b) : ∃ x, a<x ∧ x<b ∧ x-a=b-x := by
  refine ⟨a+(b-a)/2,?_,?_,?_⟩ <;> linarith

/-- 把两段预算化成区间 -/
theorem compensateShift (T a b : ℝ) : (∃ x : ℝ, a≤x ∧ b≤T-x) ↔ a+b≤T := by
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro enough
    exact ⟨T-b,by linarith,by linarith⟩

/-- 消去一个变量的四条约束 -/
theorem fourBounds (a b u v : ℝ) : (∃ x, (a≤x ∧ b≤x) ∧ x≤u ∧ x≤v) ↔ (a≤u ∧ a≤v) ∧ b≤u ∧ b≤v := by
  constructor
  · rintro ⟨x,⟨ha,hb⟩,hu,hv⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨au,av⟩,bu,bv⟩
    exact ⟨min u v,⟨le_min au av,le_min bu bv⟩,min_le_left _ _,min_le_right _ _⟩

/-- 同时容忍的最大误差 -/
theorem robustMargin (a b r : ℝ) : (∃ x : ℝ, a+r≤x ∧ x+r≤b) ↔ 2*r≤b-a := by
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro budget
    exact ⟨a+r,le_rfl,by linarith⟩

/-- 挑战：在平面预算中逐步消元 -/
theorem eliminatePair (a b c d : ℝ) : (∃ x y : ℝ, a≤x ∧ b≤y ∧ x+y≤c ∧ x-y≤d) ↔ a+b≤c ∧ 2*a≤c+d := by
  constructor
  · rintro ⟨x,y,ha,hb,hc,hd⟩
    constructor <;> linarith
  · rintro ⟨budget,shift⟩
    exact ⟨a,c-a,le_rfl,by linarith,by linarith,by linarith⟩

/-- 挑战：最大余量的中心唯一 -/
theorem uniqueCenter (a b : ℝ) (h : a≤b) : ∃! x : ℝ, a≤x ∧ x≤b ∧ (b-a)/2≤x-a ∧ (b-a)/2≤b-x := by
  refine ⟨a+(b-a)/2,?_,?_⟩
  · exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro y ⟨_,_,l,r⟩
    linarith

end OdysseyTest.IntervalFeasibility

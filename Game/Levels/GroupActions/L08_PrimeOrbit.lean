import Game.Levels.GroupActions.L07_OrbitMultiplicity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 8
Title "挑战：素数阶群的轨道长度"
Introduction "群的阶是素数 p。证明任一点的轨道大小只有一和 p 两种可能。\n\n轨道大小是一个自然数，目标要将它的所有可能值限制为两种。 需要回看相关练习时，可打开[计数状态与稳定操作](../groupactions/7)。"

Statement {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) (p : ℕ) (hp : p.Prime) (order : Nat.card G=p) : Nat.card (orbit G x)=1 ∨ Nat.card (orbit G x)=p := by
  apply (Nat.dvd_prime hp).mp
  refine ⟨Nat.card (stabilizer G x),?_⟩
  rw [OdysseyAction.multiplicity (G:=G) x,order]

Conclusion "素数阶把一般的整除关系收紧到恰好两个候选长度。"

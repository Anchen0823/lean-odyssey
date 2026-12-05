import Game.Levels.GroupActions.L07_OrbitMultiplicity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 8
Title "挑战：素数阶群的轨道长度"
Introduction "神殿的一套机关只有 p 种群操作，且 p 是素数。档案员希望在不枚举实际操作的情况下，判断某个状态的可达区域可能有多大。\n\n这是独立挑战。请利用有限群作用的数学性质证明，轨道大小只能等于 1 或 p。"

Statement {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) (p : ℕ) (hp : p.Prime) (order : Nat.card G=p) : Nat.card (orbit G x)=1 ∨ Nat.card (orbit G x)=p := by
  apply (Nat.dvd_prime hp).mp
  refine ⟨Nat.card (stabilizer G x),?_⟩
  rw [OdysseyAction.multiplicity (G:=G) x,order]

Conclusion "轨道大小整除群的阶。由于素数只有 1 和自身这两个正因数，轨道要么只包含起点，要么包含 p 个不同的状态。"

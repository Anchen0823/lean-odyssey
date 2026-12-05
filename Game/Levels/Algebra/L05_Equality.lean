import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 5
Title "什么时候刚好相等"
Introduction "仅知道误差非负还不够，测量师想知道什么时候误差恰好为零。\n\n目标是充要条件。正向从平方为零推出底数为零，再推出两个读数相同；反向则把相同的读数代入原式。"

Statement (x y : ℝ) : (x - y) ^ 2 = 0 ↔ x = y := by
  Hint "先把 ↔ 拆开。正向连接平方为零与差为零，反向利用已知的相等关系。"
  Hint (hidden := true) "正向结合 `sq_eq_zero_iff.mp` 和 `sub_eq_zero.mp`；反向可用 `rw [h]` 后 `ring`，其中 h 是相等的假设。"
  constructor
  · intro h
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp h)
  · intro h
    rw [h]
    ring

Conclusion "零误差恰好对应 x = y。你不仅能证明大小关系，也能说明什么时候取到等号。"

NewTheorem sq_eq_zero_iff sub_eq_zero

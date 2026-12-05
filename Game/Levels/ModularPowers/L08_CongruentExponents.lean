import Game.Levels.ModularPowers.L04_ReduceExponent
import Mathlib.FieldTheory.Finite.Basic

World "ModularPowers"
Level 8
Title "挑战：两个大指数的比较"
Introduction "两份航程档案的指数 r、s 模 k 同余，计时站已经知道 a^k 模 n 返回 1。档案员希望比较这两个高次幂的读数。\n\n这是独立挑战。请区分比较指数所用的模数 k 和比较结果所用的模数 n，并证明题面结论。"

Statement (a n k r s : ℕ) (h : a^k ≡ 1 [MOD n]) (hrs : r ≡ s [MOD k]) : a^r ≡ a^s [MOD n] := by
  have left := OdysseyPower.reduce a n k r h
  have right := OdysseyPower.reduce a n k s h
  change r%k = s%k at hrs
  rw [hrs] at left
  exact left.trans (Nat.ModEq.symm right)

Conclusion "把两个指数都缩减到模 k 的余数，得到相同的中间幂，再连接同余关系。指数同余与幂同余属于不同层次。"

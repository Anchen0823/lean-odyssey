import Game.Metadata
import Lean

World "Quantifiers"
Level 6
Title "与所有自然数相等的数"
Introduction "假设存在一个与所有自然数都相等的 n。选择一个由 n 决定的反例。"

Statement : ¬ ∃ n : Nat, ∀ m : Nat, n = m := by
  Hint "与 n 紧邻的数不等于 n。把它代入全称假设。"
  Hint (hidden := true) "将 hn 应用于 n + 1，比较 n 与其后继。"
  intro h
  rcases h with ⟨n, hn⟩
  specialize hn (n + 1)
  omega

Conclusion "反例可以依赖假设给出的候选见证。"

/-- 将全称假设应用到指定参数，用得到的特例替换原假设。 -/
TacticDoc specialize
NewTactic specialize

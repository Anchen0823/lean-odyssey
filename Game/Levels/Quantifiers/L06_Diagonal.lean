import Game.Metadata
import Lean

World "Quantifiers"
Level 6
Title "与所有自然数相等的数"
Introduction "假设存在一个与所有自然数都相等的 n。选择一个由 n 决定的反例。\n\n若 `h : ∀ k, P k`，输入 `specialize h (n + 1)` 会把 h 换成具体的 `P (n + 1)`。括号把整个 n + 1 当作一个输入。\n\n相关练习：[存在量词与析取](../quantifiers/5)、[两个相同的后继](../natural/7)。"

Statement : ¬ ∃ n : Nat, ∀ m : Nat, n = m := by
  Hint "与 n 紧邻的数不等于 n。把它代入全称假设。输入 `intro h`。"
  Hint (hidden := true) "将 hn 应用于 n + 1，比较 n 与其后继。"
  intro h
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨n, hn⟩`。"
  rcases h with ⟨n, hn⟩
  Hint (strict := true) "把给定参数代入假设，得到适用于当前对象的结论。"
  Hint (strict := true) (hidden := true) "输入 `specialize {hn} ({n} + 1)`。"
  specialize hn (n + 1)
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "反例可以依赖假设给出的候选见证。"

/-- 将全称假设应用到指定参数，用得到的特例替换原假设。 -/
TacticDoc specialize
NewTactic specialize

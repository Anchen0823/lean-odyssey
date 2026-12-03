import Game.Metadata

World "Invariants"
Level 4
Title "两个性质一起归纳"
Introduction "当下一步的两个性质彼此依赖，选择能同时保存两项信息的归纳命题。\n\n相关练习：[同样的初值与更新](../invariants/3)。"

Statement (P Q : Nat → Prop) (hp : P 0) (hq : Q 0) (sp : ∀ k, Q k → P (k + 1)) (sq : ∀ k, P k → Q (k + 1)) (n : Nat) : P n ∧ Q n := by
  Hint "在后继分支，归纳假设是一个合取。输入 `induction n`。"
  Hint (hidden := true) "后继步可以构造 ⟨sp k ih.2, sq k ih.1⟩。"
  induction n with
  | zero =>
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨hp, hq⟩`。"
    exact ⟨hp, hq⟩
  | succ k ih =>
    Hint "sp 需要旧的 Q，sq 需要旧的 P。先看 ih 的哪一侧可用。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨sp {k} {ih}.2, sq {k} {ih}.1⟩`。"
    exact ⟨sp k ih.2, sq k ih.1⟩

Conclusion "单独归纳只保留一半信息，将结论加强成合取就能闭合归纳步。"

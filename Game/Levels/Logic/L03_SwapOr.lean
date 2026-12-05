import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 3
Title "两条可能的路"
Introduction "旧航图说东桥或西桥至少有一座可以通行，却没有告诉你是哪一座。\n\n`P ∨ Q` 表示至少一个命题成立。不同于合取，你不能直接取出两项，只能分情况讨论。分别假设 P、Q 成立，在两种情况下证明 `Q ∨ P`。"

Statement (P Q : Prop) : P ∨ Q → Q ∨ P := by
  Hint "先引入析取假设。既然不知道哪一项成立，就分别考虑两种情况。"
  Hint (hidden := true) "若假设名为 h，输入 `rcases h with hp | hq`。第一支的 hp 对应结论右侧，第二支的 hq 对应左侧。"
  intro h
  rcases h with hp | hq
  · right
    exact hp
  · left
    exact hq

Conclusion "两种情况都检查过了。`rcases` 用来处理输入的不同情况，`left` 和 `right` 则用来选择要证明的输出分支。"

NewTactic rcases left right
/-- 从 Q 的证明构造 P ∨ Q。证明 insert 后仍保留原成员时可以使用这个方向。 -/
TheoremDoc Or.inr as "Or.inr" in "逻辑与等式"
/-- 从 P 的证明构造 P ∨ Q。 -/
TheoremDoc Or.inl as "Or.inl" in "逻辑与等式"
NewTheorem Or.inl Or.inr

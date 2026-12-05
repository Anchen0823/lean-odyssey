import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 3
Title "两条可能的路"
Introduction "已知两种可能之一成立，证明顺序调换后的析取。\n\n`P ∨ Q` 表示至少一项成立。拿到 `h : P ∨ Q` 后，输入 `rcases h with hp | hq`。竖线分出两种情况，第一种得到 hp，第二种得到 hq。目标中出现“或”时，输入 `left` 选择证明左项，或输入 `right` 选择证明右项。\n\n相关练习：[交换两个条件](../logic/2)。"

Statement (P Q : Prop) : P ∨ Q → Q ∨ P := by
  Hint "合取可同时取两项。析取需要分别讨论给你的那一项。输入 `intro h`。"
  Hint (hidden := true) "用 `rcases h with hp | hq`，然后逐个决定输出分支。"
  intro h
  Hint "要知道 {h} 给了哪一项，就分情况。输入 `rcases {h} with hp | hq`，竖线两边的名字由你选。"
  rcases h with hp | hq
  · Hint "这次得到 {hp}。先看 P 在目标 Q ∨ P 的哪一边，输入选那一边的策略。"
    Hint (strict := true) (hidden := true) "输入 `right`。"
    right
    Hint (strict := true) "对照左栏与目标。`{hp}` 的类型正好是要交出的结论。输入 `exact {hp}`。"
    exact hp
  ·
    Hint (strict := true) "选择“或”的左项，接下来只需证明这一项。输入 `left`。"
    left
    Hint (strict := true) "对照左栏与目标。`{hq}` 的类型正好是要交出的结论。输入 `exact {hq}`。"
    exact hq

Conclusion "每个输入分支都给出了构造输出所需的一项。"

NewTactic rcases left right
/-- 从 Q 的证明构造 P ∨ Q。证明 insert 后仍保留原成员时可以使用这个方向。 -/
TheoremDoc Or.inr as "Or.inr" in "逻辑与等式"
/-- 从 P 的证明构造 P ∨ Q。 -/
TheoremDoc Or.inl as "Or.inl" in "逻辑与等式"
NewTheorem Or.inl Or.inr

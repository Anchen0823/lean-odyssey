import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 7
Title "满射恢复输出集合"
Introduction "为缺少的反向包含找出输入来源，从而恢复集合等式。\n\n相关练习：[先拉回再送出](../setmaps/6)。"

Statement (f : Nat → Int) (hf : Function.Surjective f) (t : Set Int) : f '' (f ⁻¹' t) = t := by
  Hint "正向同上一关；反向把当前输出 y 交给满射条件。输入 `ext y`。"
  Hint (hidden := true) "若 hf y 给出 x 和 f x = y，就可以把这个 x 作为见证。"
  ext y
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨x, hx, rfl⟩`。"
    rcases h with ⟨x, hx, rfl⟩
    Hint (strict := true) "对照左栏与目标。`{hx}` 的类型正好是要交出的结论。输入 `exact {hx}`。"
    exact hx
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hy`。"
    intro hy
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases hf {y} with ⟨x, rfl⟩`。"
    rcases hf y with ⟨x, rfl⟩
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x}, {hy}, rfl⟩`。"
    exact ⟨x, hy, rfl⟩

Conclusion "满射使每个所需的输出都有一个可用见证。"

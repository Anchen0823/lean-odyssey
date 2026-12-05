import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 8
Title "单射恢复输入集合"
Introduction "交换往返顺序：要恢复输入集合，找出需要单射的那一行。\n\n相关练习：[满射恢复输出集合](../setmaps/7)。"

Statement (f : Nat → Int) (hf : Function.Injective f) (s : Set Nat) : f ⁻¹' (f '' s) = s := by
  Hint "见证来自 s，目标却是当前输入属于 s。两者的像相等。输入 `ext x`。"
  Hint (hidden := true) "若 he : f z = f x，则 hf he : z = x；用这个等式把 hz : z ∈ s 转为 x ∈ s。"
  ext x
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨z, hz, he⟩`。"
    rcases h with ⟨z, hz, he⟩
    Hint (strict := true) "从 `(hf` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
    Hint (strict := true) (hidden := true) "输入 `exact (hf {he}) ▸ {hz}`。"
    exact (hf he) ▸ hz
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hx`。"
    intro hx
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x}, {hx}, rfl⟩`。"
    exact ⟨x, hx, rfl⟩

Conclusion "这里使用的是从输出相等返回输入相等的能力，正好由单射提供。"

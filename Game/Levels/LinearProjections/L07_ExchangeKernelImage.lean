import Game.Levels.LinearProjections.L02_RemainderInvisible
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 7
Title "互补投影的像恰好是原来的核"
Introduction "建立双向包含，证明互补映射可以且只可以表示那些被原观测消去的向量。\n\n相关练习：[互补观测自身也是投影](../linearprojections/6)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) : LinearMap.range (LinearMap.id-p)=LinearMap.ker p := by
  Hint "从互补投影的值出发可以直接验证核条件。输入 `ext x`。"
  Hint (hidden := true) "反向对核成员取自身为原像。"
  ext x
  Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨v,rfl⟩`。"
    rintro ⟨v,rfl⟩
    Hint (strict := true) "这一步可用 `OdysseyProj.hidden`。任意向量与其投影的差落在投影的核内。"
    Hint (strict := true) (hidden := true) "输入 `exact OdysseyProj.hidden p idem {v}`。"
    exact OdysseyProj.hidden p idem v
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hx`。"
    intro hx
    Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{x},?_⟩`。"
    refine ⟨x,?_⟩
    Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change {x}-p {x}={x}`。"
    change x-p x=x
    Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change p {x}=0 at {hx}`。"
    change p x=0 at hx
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{hx},sub_zero]`。"
    rw [hx,sub_zero]

Conclusion "交换投影视角时，不可见向量成为完整的像。"

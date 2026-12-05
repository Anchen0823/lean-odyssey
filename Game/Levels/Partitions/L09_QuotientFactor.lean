import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 9
Title "挑战：在商集上唯一定义函数"
Introduction "函数在等价输入上给出相等输出。构造商集上的函数，并证明它是具有指定代表元取值的唯一函数。\n\n先看所求函数的定义域。唯一性要对每个具有指定代表元取值的函数成立。 需要回看相关练习时，可打开[后处理使划分变粗](../partitions/7)。"

Statement {α β : Type*} (r : Setoid α) (f : α → β) (h : ∀ x y, r x y → f x=f y) : ∃! g : Quotient r → β, ∀ x, g (Quotient.mk r x)=f x := by
  refine ⟨Quotient.lift f (fun x y hxy => h x y hxy), ?_, ?_⟩
  · intro x
    rfl
  · intro g hg
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact hg x

Conclusion "证明唯一性时，只需在任意代表元的等价类上比较取值。"

/-- 把彼此等价的元素识别为同一个元素的类型。 -/
DefinitionDoc Quotient as "Quotient" in "集合与划分"

/-- 将一个代表元送到商集。 -/
DefinitionDoc Quotient.mk as "Quotient.mk" in "集合与划分"

/-- 让在等价类上取值不变的函数降到商集。 -/
DefinitionDoc Quotient.lift as "Quotient.lift" in "集合与划分"

/-- 要证明每个商元素的性质，可以考察任一代表元。 -/
TheoremDoc Quotient.inductionOn as "Quotient.inductionOn" in "集合与划分"
NewDefinition Quotient Quotient.mk Quotient.lift

/-- 若两个函数在任意输入点的值相同，它们作为函数就相等。 -/
TheoremDoc funext as "funext" in "集合与划分"
NewTheorem Quotient.inductionOn funext

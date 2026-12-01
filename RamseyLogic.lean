/-
A literal (v, b) requests value b for v. A clause accepts an assignment
if some request is met, and a formula accepts it if every clause does.
-/
namespace RamseyLogic

abbrev CNF.Clause (α : Type u) := List (α × Bool)

structure CNF (α : Type u) where
  clauses : Array (CNF.Clause α)

namespace CNF

def Clause.eval (values : α → Bool) (clause : Clause α) : Bool :=
  clause.any fun literal => values literal.1 == literal.2

theorem Clause.eval_nil (values : α → Bool) : Clause.eval values [] = false := rfl

theorem Clause.eval_cons (values : α → Bool) {literal : α × Bool} {rest : Clause α} :
    Clause.eval values (literal :: rest) =
      ((values literal.1 == literal.2) || Clause.eval values rest) := rfl

def eval (values : α → Bool) (formula : CNF α) : Bool :=
  formula.clauses.all (Clause.eval values)

def Unsat (formula : CNF α) : Prop := ∀ values, eval values formula = false

end CNF
end RamseyLogic

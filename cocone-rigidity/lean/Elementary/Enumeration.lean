module
public import Elementary.Program
@[expose] public section
open OAI.TuringRigidity
namespace Elementary
namespace Prog
def tree : Prog → EncodableTree
  | .input => .nat 0
  | .num n => .nat (n+1)
  | .bin k a b => .cons (.nat 0) (.cons (.nat k) (.cons a.tree b.tree))
  | .ask a => .cons (.nat 1) a.tree
  | .sum a b => .cons (.nat 2) (.cons a.tree b.tree)
  | .call a b c => .cons (.nat 3) (.cons a.tree (.cons b.tree c.tree))
  | .loop a b c d => .cons (.nat 4) (.cons a.tree (.cons b.tree (.cons c.tree d.tree)))

def parse : EncodableTree → Prog
  | .nat 0 => .input
  | .nat (n+1) => .num n
  | .cons (.nat 0) (.cons (.nat k) (.cons a b)) => .bin k (parse a) (parse b)
  | .cons (.nat 1) a => .ask (parse a)
  | .cons (.nat 2) (.cons a b) => .sum (parse a) (parse b)
  | .cons (.nat 3) (.cons a (.cons b c)) => .call (parse a) (parse b) (parse c)
  | .cons (.nat 4) (.cons a (.cons b (.cons c d))) => .loop (parse a) (parse b) (parse c) (parse d)
  | _ => .input

instance : Countable Prog :=
  Function.Injective.countable (Function.LeftInverse.injective
    (show Function.LeftInverse parse tree from by intro t; induction t <;> simp_all [parse,tree]))
end Prog

instance : Countable {f // EFun f} := by
  apply Function.Surjective.countable (f := fun p : Prog => (⟨p.output,p,rfl⟩ : {f // EFun f}))
  rintro ⟨_,p,rfl⟩
  exact ⟨p,rfl⟩
end Elementary

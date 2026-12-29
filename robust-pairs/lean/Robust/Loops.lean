import Robust.Programs

/-!
# Programs for the scan and the two forms of oracle dialogue

All three use the same bounded loop. A successful scan changes two unary
numbers. A dialogue keeps only the reply history, one bit per round.
-/

namespace Robust
variable {L : Library} {D : Lang}

private def scanStep (f : Nat → Nat → Nat → Bool) (z : Nat × Nat × Nat × Nat) :
    Bool × (Nat × Nat) × (Nat × Nat) :=
  let (b,s) := z.2.2
  (false, (0,0), if f b s z.2.1 then (b+1,z.2.1+1) else (b,s))

private theorem scan_loop (f : Nat → Nat → Nat → Bool) (n i k : Nat) :
    loopRun (scanStep f) Prod.snd n i (scan f i) k = scan f (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change loopRun (scanStep f) Prod.snd n (i+1) (scan f (i+1)) k = _
    rw [ih, show i+1+k = i+k.succ by omega]

theorem Fast.scanN {f : Nat → Nat → Nat → Bool}
    (hf : Fast L D (fun p : Nat × Nat × Nat => f p.1 p.2.1 p.2.2)) :
    Fast L D (scan f) := by
  have step : Fast L D (scanStep f) :=
    .pair (.const false) (.pair (.const (0,0))
      (.cond (hf.comp (.pair (.comp .fst (.comp .snd .snd))
        (.pair (.comp .snd (.comp .snd .snd)) (.comp .fst .snd))))
        (.pair (Fast.add.comp (.pair (.comp .fst (.comp .snd .snd)) (.const 1)))
          (Fast.add.comp (.pair (.comp .fst .snd) (.const 1)))) (.comp .snd .snd)))
  have loop := Fast.loop (start := fun _ => (0,0)) (n := id) step
    (out := Prod.snd) .snd (.const _) .ident (by
      rintro a i ⟨b,s⟩ _
      simp only [scanStep]
      split <;> simp <;> omega)
  have eq : (fun a => loopRun (scanStep f) Prod.snd a 0 (0,0) a) = scan f := by
    funext a
    simpa only [Nat.zero_add] using scan_loop f a 0 a
  exact eq ▸ loop

private theorem headFast : Fast L D (fun w : Word => w.headD false) := by
  have h := Fast.wordCase (Fast.ident (L := L) (D := D) (α := Word)) (.const false)
    (Fast.fst.comp .snd)
  have eq : (fun w : Word => match w with | [] => false | b :: _ => b) =
      (fun w : Word => w.headD false) := by funext w; cases w <;> rfl
  rw [← eq]
  exact h

section
variable {α : Type} [Data α] {S : Strategy} {O : α × Word → Option Bool}
  {x : α → Word} {k : α → Nat}

private def partialStep (S : Strategy) (O : α × Word → Option Bool) (x : α → Word)
    (z : α × Nat × Word) : Bool × Option Bool × Word :=
  let p := S (x z.1) z.2.2
  if p.1 then (true, some (p.2.headD false), []) else
    match O (z.1, p.2) with
    | none => (true, none, [])
    | some b => (false, none, b :: z.2.2)

omit [Data α] in
private theorem play_loop (a : α) (h : Word) (i n : Nat) :
    loopRun (partialStep S O x) (fun _ => some false) a i h n =
      partialPlay S (fun q => O (a,q)) (x a) h n := by
  induction n generalizing i h with
  | zero => rfl
  | succ n ih =>
    rw [loopRun, partialPlay]
    simp only [partialStep]
    split
    · rfl
    · cases O (a, (S (x a) h).2) with
      | none => rfl
      | some b => exact ih (b :: h) (i+1)

private theorem fast_play
    (hs : Fast L D (fun p : Word × Word => S p.1 p.2)) (ho : Fast L D O)
    (hx : Fast L D x) (hk : Fast L D k) :
    Fast L D (fun a => partialPlay S (fun q => O (a,q)) (x a) [] (k a)) := by
  have p : Fast L D (fun z : α × Nat × Word => S (x z.1) z.2.2) :=
    .comp hs (.pair (hx.comp .fst) (.comp .snd .snd))
  have step : Fast L D (partialStep S O x) :=
    .cond (.comp .fst p)
      (.pair (.const true) (.pair (.comp .someB (headFast.comp (.comp .snd p))) (.const [])))
      (.optCase (g := fun z : (α × Nat × Word) × Bool => (false, (none : Option Bool), z.2 :: z.1.2.2))
        (ho.comp (.pair .fst (.comp .snd p))) (.const (true,none,[]))
        (.pair (.const false) (.pair (.const none)
          (Fast.cons.comp (.pair .snd (.comp .snd (.comp .snd .fst)))))))
  have loop := Fast.loop (start := fun _ => []) step (out := fun _ => some false)
    (.const _) (.const _) hk (by
      intro a i h _
      simp only [partialStep]
      split
      · simp
      · split <;> simp <;> omega)
  have eq : (fun a => loopRun (partialStep S O x) (fun _ => some false) a 0 [] (k a)) =
      (fun a => partialPlay S (fun q => O (a,q)) (x a) [] (k a)) :=
    funext fun a => play_loop a [] 0 _
  exact eq ▸ loop
end

theorem Fast.partialRun {S : Strategy} {c : Cert} {k : Word → Nat}
    (hs : Fast L D (fun p : Word × Word => S p.1 p.2))
    (hc : Fast L D (fun p : Word × Nat => c p.1 p.2)) (hk : Fast L D k) :
    Fast L D (fun p : Word × Nat => partialPlay S (fun q => c q p.2) p.1 [] (k p.1)) :=
  fast_play (O := fun z : (Word × Nat) × Word => c z.2 z.1.2) hs
    (hc.comp (.pair .snd (.comp .snd .fst))) .fst (hk.comp .fst)

private theorem total_play (S : Strategy) (O : Lang) (x h : Word) (n : Nat) :
    partialPlay S (fun q => some (O q)) x h n = some (play S O x h n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [partialPlay, play]
    split
    · rfl
    · exact ih _

theorem Fast.interact {α} [Data α] {S : Strategy} {O : α × Word → Bool} {x : α → Word}
    {k : α → Nat} (hs : Fast L D (fun p : Word × Word => S p.1 p.2))
    (ho : Fast L D O) (hx : Fast L D x) (hk : Fast L D k) :
    Fast L D (fun a => runS S (fun q => O (a,q)) (x a) (k a)) := by
  have h := fast_play hs (Fast.someB.comp ho) hx hk
  have g := Fast.optCase (g := @Prod.snd α Bool) h (.const false) .snd
  simp only [total_play] at g
  exact g

end Robust

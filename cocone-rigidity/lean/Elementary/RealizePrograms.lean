module
public import Elementary.Degrees
public import Elementary.Conclusion

/-! # A repertoire of switch programs

Each program takes its arguments by binary interleaving. The first two
operators have a further fixed parameter W. Every complete switch can be
run using one elementary reduction on the interleaving of W, five
auxiliaries and four varying test inputs. -/
@[expose] public section
open OAI.TuringRigidity
open TT (ojoin evens odds)
namespace Elementary.Realize

abbrev Op := { f : Oracle → Oracle // EFun f }
abbrev Instruction := Op × Op × Op × Op × (Fin 4 → Op)
abbrev Program := Fin 3 → Instruction

def auxJoin (p : Aux) : Oracle := ojoin p.1 (quadJoin p.2)

def pair (f : Op) (X Y : Oracle) : Oracle := f.val (ojoin X Y)

def array (W : Oracle) (f : Op) (X : Oracle) (D : Quad) : Oracle :=
  f.val (ojoin W (auxJoin (X, D)))

def realize (W : Oracle) (f : Instruction) : SwitchPrograms :=
  ⟨array W f.1, array W f.2.1, pair f.2.2.1, pair f.2.2.2.1,
    fun i => pair (f.2.2.2.2 i)⟩

def repertoire (W : Oracle) (f : Program) (a : Fin 3) : SwitchPrograms :=
  realize W (f a)

theorem quad_continuous : Continuous quadJoin := by
  have h (i j : Fin 4) : Continuous fun D : Quad => ojoin (D i) (D j) :=
    TT.continuous_ojoin.comp ((continuous_apply (A := fun _ : Fin 4 => Oracle) i).prodMk (continuous_apply j))
  exact TT.continuous_ojoin.comp ((h 0 1).prodMk (h 2 3))

theorem aux_continuous : Continuous auxJoin :=
  TT.continuous_ojoin.comp (continuous_fst.prodMk (quad_continuous.comp continuous_snd))

theorem regular (W : Oracle) (f : Instruction) : (realize W f).Regular := by
  have hp (g : Op) : Continuous fun z : Oracle × Oracle => pair g z.1 z.2 :=
    g.property.continuous.comp TT.continuous_ojoin
  have ha (g : Op) : Continuous fun z : Aux => array W g z.1 z.2 :=
    g.property.continuous.comp (TT.continuous_ojoin.comp (continuous_const.prodMk aux_continuous))
  exact ⟨ha _, ha _, hp _, hp _, fun _ => hp _⟩

/-- One fixed program computes a family of reals from a family of inputs. -/
def Uniform {σ : Type} (Y X : σ → Oracle) : Prop :=
  ∃ f, EFun f ∧ ∀ t, X t = f (Y t)

section
variable {σ : Type} {Y X V : σ → Oracle} {D : σ → Quad}

theorem Uniform.id (Y : σ → Oracle) : Uniform Y Y := ⟨_, ef_id, fun _ => rfl⟩

theorem Uniform.apply (hx : Uniform Y X) {g} (hg : EFun g) :
    Uniform Y (fun t => g (X t)) := by
  obtain ⟨f,hf,h⟩ := hx
  exact ⟨_,hg.comp hf,fun t => congrArg g (h t)⟩

theorem Uniform.join (hx : Uniform Y X) (hv : Uniform Y V) :
    Uniform Y (fun t => ojoin (X t) (V t)) := by
  obtain ⟨f,hf,h⟩ := hx
  obtain ⟨g,hg,k⟩ := hv
  exact ⟨_,hf.join hg,fun t => congrArg₂ ojoin (h t) (k t)⟩

theorem Uniform.left (h : Uniform Y (fun t => ojoin (X t) (V t))) :
    Uniform Y X := by
  simpa only [TT.evens_ojoin] using h.apply ef_evens

theorem Uniform.right (h : Uniform Y (fun t => ojoin (X t) (V t))) :
    Uniform Y V := by
  simpa only [TT.odds_ojoin] using h.apply ef_odds

def UniformQuad (Y : σ → Oracle) (D : σ → Quad) : Prop :=
  ∀ i, Uniform Y (fun t => D t i)

theorem UniformQuad.pack (h : UniformQuad Y D) : Uniform Y (fun t => quadJoin (D t)) :=
  ((h 0).join (h 1)).join ((h 2).join (h 3))

theorem Uniform.unpack (h : Uniform Y (fun t => quadJoin (D t))) : UniformQuad Y D := by
  unfold quadJoin at h
  intro i
  fin_cases i
  · exact h.left.left
  · exact h.left.right
  · exact h.right.left
  · exact h.right.right

theorem UniformQuad.toggle {E : σ → Quad} (hd : UniformQuad Y D) (he : UniformQuad Y E)
    (i : Fin 4) : UniformQuad Y fun t => Switch.toggle i (D t) (E t) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Switch.toggle,Function.update_self] using he i
  · simpa only [Switch.toggle,Function.update_of_ne h] using hd j

theorem Uniform.pair (hx : Uniform Y X) (hv : Uniform Y V) (f : Op) :
    Uniform Y (fun t => pair f (X t) (V t)) :=
  (hx.join hv).apply f.property

variable {W : Oracle}

theorem Uniform.array (hw : Uniform Y (fun _ => W)) (hx : Uniform Y X)
    (hd : UniformQuad Y D) (f : Op) : Uniform Y (fun t => array W f (X t) (D t)) :=
  (hw.join (hx.join hd.pack)).apply f.property

private theorem iterate (hw : Uniform Y (fun _ => W)) (f g : Instruction)
    (l : List (Fin 4)) {E : σ → Quad} (hx : Uniform Y X)
    (hd : UniformQuad Y D) (he : UniformQuad Y E) :
    let R := Decoder.combine (fun _ => realize W f) (fun _ => realize W g) 0
    Uniform Y (fun t => (R.gates.iter l).forward (X t) (D t) (E t)) ∧
    Uniform Y (fun t => (R.gates.iter l).backward (X t) (D t) (E t)) := by
  induction l generalizing X D E with
  | nil => exact ⟨hw.array hx hd f.1,hw.array hx hd f.2.1⟩
  | cons i l ih =>
    have h := (ih hx hd he).1
    have h' := (ih h (hd.toggle he i) (he.toggle hd i)).2
    exact ⟨h',h'⟩

end

/-- Finite composition of all sixteen corners uses one uniform reduction,
even though the four argument oracles vary. -/
theorem assembled_uniform (W : Oracle) (f g : Program) (F : Oracle → Oracle)
    (p : Aux) (a : Fin 3) :
    let R := Decoder.combine (repertoire W f) (repertoire W g)
    let Y := ojoin W (auxJoin (SwitchPrograms.images F p))
    ∃ u, EFun u ∧ ∀ U, Decoder.assembled R F p a U = u (ojoin Y (quadJoin U)) := by
  let L := F p.1
  let D := F ∘ p.2
  let Y := ojoin W (ojoin L (quadJoin D))
  let Z : Quad → Oracle := fun U => ojoin Y (quadJoin U)
  have h : Uniform Z (fun U => ojoin Y (quadJoin U)) := Uniform.id Z
  have hu : UniformQuad Z id := Uniform.unpack (D := id) h.right
  have hy : Uniform Z (fun _ => ojoin W (ojoin L (quadJoin D))) := h.left
  have hw : Uniform Z (fun _ => W) := hy.left
  have hl : Uniform Z (fun _ => L) := hy.right.left
  have hd : UniformQuad Z (fun _ => D) := Uniform.unpack (D := fun _ => D) hy.right.right
  let E : Quad → Quad := fun U i => pair ((g a).2.2.2.2 i) (D i) (U i)
  have he : UniformQuad Z E := fun i => (hd i).pair (hu i) _
  have h' := (iterate hw (f a) (g a) Switch.slots hl hd he).1
  exact h'.pair (hl.pair (hu 0) (f a).2.2.2.1) (f a).2.2.1

end Elementary.Realize

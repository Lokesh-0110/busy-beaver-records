import Separation.Transport
import Separation.Iterate

/-!
# No measurable representative can satisfy the order laws

A single point and countably many translations suffice to realise the
finite grid in the counting lemma. We do not choose any good sections.
-/
namespace Sep

private theorem grid {R : World → Prop} {w : World} {k : Nat}
    (h : Gen w k R) (u v : Nat → Real)
    (hu : ∀ i, Quiet k (u i)) (hv : ∀ j, Quiet k (v j)) :
    ∃ (g : Duo) (X Y : Real), ∀ i j, R (g, add X (u i), add Y (v j)) := by
  let f (i j : Nat) (z : World) : World := (z.1,translate z.2 (u i) (v j))
  have lifted (i j : Nat) : Gen w k (fun z => R (f i j z)) := by
    have hf : Cont (f i j) := cont_fst.pair
      (((cont_fst.comp cont_snd).add (cont_const (u i))).pair
       ((cont_snd.comp cont_snd).add (cont_const (v j))))
    have he : ∀ z, f i j (f i j z) = z := by
      intro z
      simp [f,translate,undo]
    have a := Generic.pull h hf (hf.spreads_of_involutive he)
    apply (a.atBall w k).monoOn
    intro z hz b
    exact b (ag_trans hz ⟨ag_refl _, (hu i).agree _, (hv j).agree _⟩)
  obtain ⟨z,_,hz⟩ := (Gen.all fun i => Gen.all (lifted i)).exists
  exact ⟨z.1,z.2.1,z.2.2,hz⟩

private theorem contradiction {F p q a : Real → Real} {r j cp cq ca : Nat}
    {δ : Real} {w : World} {k : Nat} (hr : 0 < r)
    (hd : ∀ i, r ≤ i → δ i = false) (hp : Cost p cp) (hq : Cost q cq)
    (ha : Cost a ca) (h : Gen w k (Good F p q a r j δ)) : False := by
  obtain ⟨K,C,bound⟩ := iterate_bound (F := F) (j := j) hr hd hp hq ha
  obtain ⟨n,u,v,hu,hv,collide⟩ := counting F k K C
  obtain ⟨g,X,Y,allGood⟩ := grid h u v hu hv
  obtain ⟨i,i',l,same,diff⟩ := collide X Y
  exact diff (bound g _ _ _ n (allGood i l) (allGood i' l) same)

theorem noMeasIso {E P : Model} (e : Rich E) (p : Fast P) (iso : Iso E P)
    (hf : Meas iso.f) : False := by
  obtain ⟨i,l,g,k,hp,hq⟩ := laws iso hf e
  obtain ⟨j,r,u,v,hr,hu,hv,bu,bv⟩ := expose iso hf g.1 (k+3)
  have pos : 0 < r := by omega
  let d := delta r u v
  have hd : ∀ t, r ≤ t → d t = false := by
    intro t ht
    simp [d,delta,Nat.not_lt.mpr ht]
  have ht := Gen.all fun m => workGeneric hp hq hr hu hv bu bv
    ((cont_tail m).comp cont_query)
  obtain ⟨a,w,b,hw,hb,ha⟩ := initProgram iso hf e pos d ((u,g.2),zero,zero)
  obtain ⟨cp,cp'⟩ := p i
  obtain ⟨cq,cq'⟩ := p l
  obtain ⟨ca,ca'⟩ := p a
  exact contradiction (j := j) (w := w) (k := b) pos hd cp' cq' ca'
    (ha.and (ht.sub hw hb))

end Sep

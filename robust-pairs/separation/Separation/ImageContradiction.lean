import Separation.ImageTransport
import Separation.Iterate

/-!
# An elementary address scan defeats fixed polynomial simulations

For a countable family of translations of the two input oracles, choose
one world at which *all* simulations are valid. The address distinguishing
a collision of the first oracle's transcripts may depend on that world.
This is why the translations are selected before invoking Baire category.
-/

namespace Sep.Image

private def change (u v : Real) (w : World) : World :=
  (w.1, translate w.2 u v)

private theorem pullChange {A : World → Prop} {x : World} {k : Nat}
    (g : Gen x k A) {u v : Real} (hu : Quiet k u) (hv : Quiet k v) :
    Gen x k (fun w => A (change u v w)) := by
  have hc : Cont (change u v) :=
    cont_fst.pair (((cont_fst.comp cont_snd).add (cont_const u)).pair
      ((cont_snd.comp cont_snd).add (cont_const v)))
  have hs := hc.spreads_of_involutive (by intro w; simp [change, translate, undo])
  apply Generic.mono (Generic.pull g hc hs)
  intro w hw h
  exact hw ⟨h.1, ag_trans h.2.1 (hu.agree _), ag_trans h.2.2 (hv.agree _)⟩

theorem impossible {P : Model} (fast : Fast P) {F : Real → Real}
    {r j k i l b : Nat} {δ : Real} {x : World}
    (hr : 0 < r) (hd : ∀ s, r ≤ s → δ s = false)
    (h : Gen x k (Good F (P.run i) (P.run l) (P.run b) r j δ)) : False := by
  obtain ⟨cp,hp⟩ := fast i
  obtain ⟨cq,hq⟩ := fast l
  obtain ⟨ca,ha⟩ := fast b
  obtain ⟨K,C,test⟩ := iterate_bound (F := F) (j := j) hr hd
    (show Cost (P.run i) cp from hp) (show Cost (P.run l) cq from hq)
    (show Cost (P.run b) ca from ha)
  obtain ⟨n,u,v,hu,hv,clash⟩ := counting F k K C
  obtain ⟨w,_,all⟩ := (Gen.all fun s => Gen.all fun t => pullChange h (hu s) (hv t)).exists
  obtain ⟨s,s',t,agree,differ⟩ := clash w.2.1 w.2.2
  exact differ (test w.1 (add w.2.1 (u s)) (add w.2.1 (u s')) (add w.2.2 (v t))
    n (all s t) (all s' t) agree)

end Sep.Image

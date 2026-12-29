import Robust.ClassicWire

namespace Robust.Classic
open Low

instance : Wire Config := ⟨fun s => pack (s.pc,s.tapes,s.buffer)⟩

theorem unpackFP {D : Lang} : FP D (fun s : Config => (s.pc,s.tapes,s.buffer)) :=
  .recode (fun s => (s.pc,s.tapes,s.buffer)) .ident (fun _ => rfl) (fun _ => rfl)

theorem configFP {D : Lang} :
    FP D (fun p : Nat × List Tape × Word => Config.mk p.1 p.2.1 p.2.2) :=
  .recode (fun s => s) .ident (fun _ => rfl) (fun _ => rfl)

end Robust.Classic

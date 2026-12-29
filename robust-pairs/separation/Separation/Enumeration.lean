import Separation.Tapes

/-! # Enumerating clocked multitape oracle programs -/
namespace Sep.Bin
open Robust Robust.Classic

private def instruction (n : Nat) : Instr :=
  let t := (unpair n).1
  let a := (unpair n).2
  match t with
  | 0 => .halt false
  | 1 => .halt true
  | 2 => .jump a
  | 3 => .left a
  | 4 => .right a
  | 5 => .write a none
  | 6 => .write a (some false)
  | 7 => .write a (some true)
  | 8 =>
    let (i,b) := unpair a
    let (j,c) := unpair b
    .branch i j (unpair c).1 (unpair c).2
  | 9 => .emit false
  | 10 => .emit true
  | _ => .query (unpair a).1 (unpair a).2

private def numeric : Instr → Nat
  | .halt false => joinNat 0 0
  | .halt true => joinNat 1 0
  | .jump a => joinNat 2 a
  | .left a => joinNat 3 a
  | .right a => joinNat 4 a
  | .write a none => joinNat 5 a
  | .write a (some false) => joinNat 6 a
  | .write a (some true) => joinNat 7 a
  | .branch i j k l => joinNat 8 (joinNat i (joinNat j (joinNat k l)))
  | .emit false => joinNat 9 0
  | .emit true => joinNat 10 0
  | .query i j => joinNat 11 (joinNat i j)

private theorem instruction_numeric (u : Instr) : instruction (numeric u) = u := by
  cases u with
  | halt b | emit b => cases b <;> simp [instruction,numeric]
  | write i c => rcases c with (_|(_|_)) <;> simp [instruction,numeric]
  | _ => simp [instruction,numeric]

private def program : Nat → Nat → List Instr
  | 0, _ => []
  | n+1, a => instruction (unpair a).1 :: program n (unpair a).2

private def table : List Instr → Nat
  | [] => 0
  | u :: p => joinNat (numeric u) (table p)

private theorem program_table (p : List Instr) : program p.length (table p) = p := by
  induction p <;> simp [program, table, instruction_numeric, *]

def machine (i : Nat) := program (unpair (unpair i).2).1 (unpair (unpair i).2).2
def height (i : Nat) := (unpair i).1

def universal (e : Bool) (i : Nat) (X : Real) : Real :=
  real (answer e (machine i) (height i) (lang X))

theorem universal_iff (e : Bool) (X Y : Real) :
    Red (universal e) X Y ↔ Reduces e (lang X) (lang Y) := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [universal,to_lang]
    exact ansReduces _ _ _
  · rintro ⟨p,k,h⟩
    refine ⟨joinNat k (joinNat p.length (table p)), ?_⟩
    simp only [universal,machine,height,unpair_joinNat,program_table,answer_eq h,to_real]

end Sep.Bin

import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.HasherKept
import BtcLean.Impl.ISA.X86.HasherEnv

/-!
  # The frame of x86-64 SignatureHashSchnorr

  The prologue pushes six registers and stores the stack guard and the
  result pointer.

  Checked claims:
  * The prologue changes only the frame.
  * The saved values read back from their slots.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open Hasher (Routine)
open StackBlock (spots spotStore)

set_option maxRecDepth 65536

/-- The linked address of SignatureHashSchnorr. -/
abbrev here : Word := coreAMD64SignatureHashSchnorrBase

/-- SignatureHashSchnorr with its 424-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreAMD64SignatureHashSchnorr
  size := 4528

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 416#64) (r 15)
  let m := storeLE 8 m (sp + 408#64) (r 14)
  let m := storeLE 8 m (sp + 400#64) (r 13)
  let m := storeLE 8 m (sp + 392#64) (r 12)
  let m := storeLE 8 m (sp + 384#64) (r 5)
  let m := storeLE 8 m (sp + 376#64) (r 3)
  let m := storeLE 8 m (sp + 16#64) (r 7)
  storeLE 8 m (sp + 360#64) guard

/-- The slot of each saved register and of the result pointer. -/
def table : List (Word × Nat) :=
  [(16#64, 7), (376#64, 3), (384#64, 5), (392#64, 12), (400#64, 13), (408#64, 14), (416#64, 15)]

/-- The slot of the stack guard. -/
abbrev own : Word := 360#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := RV64.Hasher.Kept table own

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 424)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 424)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 424) :
      Changes (spots sp [(0#64, 424)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 424)) (by simp) fit b v)
  unfold framed
  iterate 8
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, Scan.read_eight]

end BtcLean.Impl.ISA.X86.SchnorrHash

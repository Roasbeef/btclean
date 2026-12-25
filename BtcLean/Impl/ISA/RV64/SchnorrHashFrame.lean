import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.RV64.HasherKept

/-!
  # The stack frame of RV64 SignatureHashSchnorr

  The routine keeps 448 bytes of locals and saved registers above its
  stack pointer. The prologue saves thirteen registers and the stack
  guard.

  Checked claims:
  * The prologue writes only the 448 bytes of the frame.
  * Every saved value can be read back from its slot.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open Hasher (Routine)
open StackBlock (spots spotStore)

set_option maxRecDepth 65536

/-- The linked address of SignatureHashSchnorr. -/
abbrev here : Word := coreRV64SignatureHashSchnorrBase

/-- SignatureHashSchnorr with its 448-byte frame. -/
abbrev routine : Routine where
  base := here
  code := coreRV64SignatureHashSchnorr
  size := 4544

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 376#64) (r 23)
  let m := storeLE 8 m (sp + 424#64) (r 9)
  let m := storeLE 8 m (sp + 328#64) guard
  let m := storeLE 8 m (sp + 432#64) (r 8)
  let m := storeLE 8 m (sp + 416#64) (r 18)
  let m := storeLE 8 m (sp + 408#64) (r 19)
  let m := storeLE 8 m (sp + 400#64) (r 20)
  let m := storeLE 8 m (sp + 392#64) (r 21)
  let m := storeLE 8 m (sp + 384#64) (r 22)
  let m := storeLE 8 m (sp + 440#64) (r 1)
  let m := storeLE 8 m (sp + 368#64) (r 24)
  let m := storeLE 8 m (sp + 360#64) (r 25)
  let m := storeLE 8 m (sp + 352#64) (r 26)
  storeLE 8 m (sp + 344#64) (r 27)

/-- The slot of each saved register. -/
def table : List (Word × Nat) :=
  [(344#64, 27), (352#64, 26), (360#64, 25), (368#64, 24), (376#64, 23), (384#64, 22),
    (392#64, 21), (400#64, 20), (408#64, 19), (416#64, 18), (424#64, 9), (432#64, 8),
    (440#64, 1)]

/-- The slot of the stack guard. -/
abbrev own : Word := 328#64

/-- The registers and the guard are in their slots. -/
abbrev Kept := Hasher.Kept table own

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 448)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 448)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 448) :
      Changes (spots sp [(0#64, 448)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 448)) (by simp) fit b v)
  unfold framed
  iterate 14
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.SchnorrHash

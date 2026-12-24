import BtcLean.Impl.ISA.RV64.WitnessHashFrame

/-!
  # The stack frame of RV64 SignatureHash

  The prologue saves thirteen registers, the stack guard, the result
  pointer and the hash type. The version-zero path never writes these
  slots again, so the epilogue finds them unchanged.

  Checked claims:
  * The prologue writes only the 832 bytes of the frame.
  * Every saved value can be read back from its slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536


variable {p : Permissions} {sp guard : Word} {m heap : Memory} {r : Nat → Word}

/-- The frame after the prologue, from the registers at entry. -/
def framed (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 776#64) (r 21)
  let m := storeLE 8 m (sp + 800#64) (r 18)
  let m := storeLE 8 m (sp + 728#64) (r 27)
  let m := storeLE 8 m (sp + 816#64) (r 8)
  let m := storeLE 8 m (sp + 808#64) (r 9)
  let m := storeLE 8 m (sp + 824#64) (r 1)
  let m := storeLE 8 m (sp + 792#64) (r 19)
  let m := storeLE 8 m (sp + 784#64) (r 20)
  let m := storeLE 8 m (sp + 768#64) (r 22)
  let m := storeLE 8 m (sp + 760#64) (r 23)
  let m := storeLE 8 m (sp + 752#64) (r 24)
  let m := storeLE 8 m (sp + 744#64) (r 25)
  let m := storeLE 8 m (sp + 736#64) (r 26)
  let m := storeLE 8 m (sp + 712#64) guard
  let m := storeLE 8 m (sp + 56#64) (r 10)
  storeLE 8 m (sp + 48#64) (r 14)

/-- The slot of each saved register. The last two are the hash type and
the result pointer. -/
def table : List (Word × Nat) :=
  [(728#64, 27), (736#64, 26), (744#64, 25), (752#64, 24), (760#64, 23), (768#64, 22),
    (776#64, 21), (784#64, 20), (792#64, 19), (800#64, 18), (808#64, 9), (816#64, 8),
    (824#64, 1), (56#64, 10), (48#64, 14)]

/-- The frame ranges that must survive until the return. -/
def slots : List (Word × Nat) := (712#64, 8) :: table.map fun q => (q.1, 8)

/-- The prologue writes only the frame. -/
theorem framed_changes (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Changes (spots sp [(0#64, 832)]) m (framed m sp guard r) := by
  have step {a b : Memory} (h : Changes (spots sp [(0#64, 832)]) a b) (o v : Word)
      (fit : (o - 0#64).toNat + 8 ≤ 832) :
      Changes (spots sp [(0#64, 832)]) a (storeLE 8 b (sp + o) v) :=
    h.trans (spotStore (r := (0#64, 832)) (by simp) fit b v)
  unfold framed
  iterate 16
    refine step ?_ _ _ (by decide)
  exact Changes.refl

/-- The values that the return path and the preimage read from the frame. -/
structure Kept (m : Memory) (sp guard : Word) (r : Nat → Word) : Prop where
  /-- The registers in their slots. -/
  regs : ∀ q ∈ table, readLE m (sp + q.1) 8 = r q.2
  /-- The stack guard. -/
  guard : readLE m (sp + 712#64) 8 = guard

/-- The prologue stores the values that are read back later. -/
theorem framed_kept (m : Memory) (sp guard : Word) (r : Nat → Word) :
    Kept (framed m sp guard r) sp guard r := by
  constructor
  · simp (disch := decide) only [table, List.forall_mem_cons, framed, DisjointRead.read_field,
      Scan.read_eight, List.not_mem_nil, false_implies, implies_true, and_self]
  · simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]

/-- Writes outside the slots preserve them. -/
theorem Kept.after {rs : List (Word × Nat)} (h : Kept m sp guard r) (keep : Changes rs m heap)
    (gap : ∀ q ∈ slots, Clear rs (sp + q.1) q.2) : Kept heap sp guard r :=
  ⟨fun q mem => (keep.read (gap (q.1, 8)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, mem, rfl⟩)))).trans (h.regs q mem),
    (keep.read (gap (712#64, 8) List.mem_cons_self)).trans h.guard⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash

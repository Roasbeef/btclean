import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # The inputs of a called routine on x86-64

  A call stores only the return address below the frame. The slices that the
  caller passes are not there.

  Checked claims:
  * A slice of the caller is a slice of the callee, with the same bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret base src : Word}
  {depth d slots cost n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {code : List UInt8}

/-- The call keeps the frame of the caller. -/
theorem Kept.entered (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth) :
    Kept p H L sp g depth I start first l cost u.mem := by
  simpa using h.step (rs := []) (at_.hidden h.frame deep) (fun q mem => ⟨h.inside q mem, nofun⟩)
    nofun

/-- A slice of the caller is a slice of the callee. -/
theorem Kept.passes (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top)
    (source : Source p H ⟨sp, depth, L.top⟩ m src n) :
    Source p H ⟨u.regs 4, d, slots⟩ u.mem src n := by
  have safe : Source p H ⟨sp, depth, L.top⟩ u.mem src n :=
    ⟨source.1, source.2.1.mono fun _ s => s.grown (at_.hidden h.frame (by omega)).grown,
      source.2.2⟩
  have inner := safe.callee (k := 8) (d := d) (top := slots) h.frame.held deep fits
  rwa [show (StackArea.mk sp depth L.top).callee 8 d slots = ⟨u.regs 4, d, slots⟩ from
    congrArg (fun b => (⟨b, d, slots⟩ : StackArea)) at_.1.stack.symm] at inner

/-- A word of a slice is unchanged. -/
theorem Kept.load (h : Kept p H L sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, L.top⟩ first src n) (off k : Nat) (fits : off + k ≤ n) :
    readLE m (src + BitVec.ofNat 64 off) k = readLE first (src + BitVec.ofNat 64 off) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show m (src + BitVec.ofNat 64 (off + k)) = _ from h.same source (off + k) (by omega)]

/-- The bytes of the slice are unchanged. -/
theorem Kept.bytes (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (source : Source p H ⟨sp, depth, L.top⟩ m src code.length) (stored : Stored src code m) :
    Stored src code u.mem := fun i hi =>
  ((at_.hidden h.frame deep).kept _ (source.2.1.2 i hi) nofun).trans (stored i hi)

end BtcLean.Impl.ISA.X86

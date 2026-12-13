import BtcLean.Impl.ISA.RV64.WitnessCopied

/-!
  # Memory before the RV64 witness allocation

  The witness routine has spilled its saves, written the version
  and cleared the temporary vector. None of those stores can change
  a live read outside the frame and version destination.

  Checked claims:
  * The guard and saved registers are still in their original slots.
  * The stored version and disjoint input reads survive to the call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {k : Nat} {a : Word} {n : Nat}

/-- The version store sits between the prologue and the three
stores to the temporary vector in the stack frame. -/
def Writes (r : Nat → Word) (m heap : Memory) (sp guard : Word) (k : Nat) : Prop :=
  ∃ mid, Saved r m mid sp guard ∧ Framed (storeLE 4 mid (r 11) (word k)) heap sp 24

/-- Reads outside both written regions keep their entry values. -/
theorem Writes.read (h : Writes r m heap sp guard k)
    (frame : DisjointRead sp 96 a n) (version : DisjointRead (r 11) 4 a n) :
    readLE heap a n = readLE m a n := by
  obtain ⟨mid, saved, temp⟩ := h
  rw [temp _ _ (Output.narrow frame (by decide : 24 ≤ 96)), version.read_store]
  exact saved.1 _ _ frame

/-- A separate executable image remains mapped after the three
temporary stores and the version write. -/
theorem Writes.mapped {image : Array (BitVec 8)} (h : Writes r m heap sp guard k)
    (frame : DisjointRead sp 96 a image.size) (version : DisjointRead (r 11) 4 a image.size)
    (code : Text.Mapped a image m) : Text.Mapped a image heap := by
  obtain ⟨mid, saved, temp⟩ := h
  exact temp.mapped (Output.narrow frame (by decide))
    ((saved.1.mapped frame code).afterStore (a := r 11) 4 (word k) version)

/-- The original program bytes survive to the allocation. -/
theorem Writes.program (h : Writes r m heap sp guard k)
    (view : ScriptRange m data stop bytes)
    (frame : DisjointRead sp 96 data bytes.length)
    (version : DisjointRead (r 11) 4 data bytes.length) :
    ScriptRange heap data stop bytes := by
  apply view.after
  intro i hi
  have byte := h.read (frame.field i 1 (by omega)) (version.field i 1 (by omega))
  rw [readByte, readByte] at byte
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) byte

/-- The version field receives the decoded 32-bit value. -/
theorem Writes.version (h : Writes r m heap sp guard k) (gap : DisjointRead (r 11) 4 sp 96) :
    (readLE heap (r 11) 4).truncate 32 = (word k).truncate 32 := by
  obtain ⟨mid, saved, temp⟩ := h
  rw [temp _ _ (Output.narrow gap.flip (by decide : 24 ≤ 96))]
  exact readLE_store32 ..

/-- The temporary header and version writes preserve the guard and
caller spills at the top of the frame. -/
theorem Writes.spills (h : Writes r m heap sp guard k) (gap : DisjointRead (r 11) 4 sp 96) :
    Spills r heap sp (readLE m guard 8) := by
  obtain ⟨mid, saved, temp⟩ := h
  apply saved.2.after
  intro i lo hi
  have away : DisjointRead sp 24 (sp + word i) 8 := by
    intro j hj
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [temp _ _ away]
  exact (gap.field i 8 hi).read_store ..

end BtcLean.Impl.ISA.RV64.Verify.Witness

import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullDelete
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingMemory

/-!
  # Preserved RV64 CHECKSIG memory for a null signature

  The input vectors belong to the caller, including one unallocated
  vector. The nested encoding and checker calls use the scratch space
  already released by the deletion scan.

  Checked claims:
  * Deleting the one-byte OP_0 pattern leaves the complete locking program.
  * The fixed code, saved registers, guard, version and header reads
    survive subsequent writes confined to the nested frames.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper retains the complete locking script and the original
caller outside the frames used for encoding and verification. -/
structure NullMemory (hash : List UInt8) (t : State) (m : Memory) : Prop where
  /-- The linked image still contains both checker and interpreter. -/
  image : ImageAt hash m
  /-- All writes stay in the helper frames below the interpreter. -/
  frame : Framed t.mem m deleteScratch 576
  /-- The caller's saved registers and canary remain available. -/
  saved : CheckSaved t.regs m
  /-- The guard value is still the original one. -/
  guard : readLE m 0x6028 8 = 0xc0ffee
  /-- This is the base script version. -/
  version : readLE m (checkFrame + 20) 4 = 0
  /-- The full locking script is inline. -/
  length : readLE m (checkFrame + 84) 4 = 25
  /-- No opcode or byte of the hash was removed. -/
  code : Core.ScriptRange m (lockAt 0) (lockAt 25) (Script.payToPubKeyHashScript hash)

/-- The deletion return still contains the saved caller and the full
25-byte program, and the returned deletion count is zero. -/
theorem NullBuilt.memory (h : NullBuilt hash array t out bits)
    (call : AtDelete array out z bits) (done : Deleted hash [] z y)
    (size : hash.length = 20) : y.regs 10 = 0 ∧ NullMemory hash t y.mem := by
  obtain ⟨zero, len, code⟩ := done.unchangedNull size
  have frame := done.output.frame
  rw [call.mem] at frame
  refine ⟨zero, done.image, ?_, frame.saved h.saved,
    (frame _ _ (away (by decide)) (away (by decide))).trans h.inputs.guard,
    (frame _ _ (away (by decide)) (away (by decide))).trans h.version, len, code⟩
  intro a k gap
  exact (frame a k (gap.storeField 0 336 (by decide))
    (gap.storeField 392 32 (by decide))).trans (h.frame a k gap)

/-- A subsequent nested frame cannot change a caller read. -/
theorem NullMemory.nested (h : NullMemory hash t m)
    (frame : Framed m heap deleteScratch 336) : Framed t.mem heap deleteScratch 576 :=
  fun a k gap => (frame a k (gap.storeField 0 336 (by decide))).trans (h.frame a k gap)

/-- The encoder and checker may reuse the retired scan frames while
retaining all of the helper's live objects and saved fields. -/
theorem NullMemory.after (h : NullMemory hash t m)
    (frame : Framed m heap deleteScratch 336) : NullMemory hash t heap := by
  have same : DeleteFrame m heap := fun _ _ gap _ => frame _ _ gap
  have image : ImageAt hash heap := by
    intro p hp
    have gap : DisjointRead deleteScratch 336 p 1 := by
      apply away
      have low : deleteScratch.toNat = 29728 := rfl
      unfold staticByte at hp
      omega
    simpa [word] using
      (frame.byte gap (by decide : 0 < 1)).trans (by simpa [word] using h.image p hp)
  have apart : DisjointRead deleteScratch 336 (lockAt 0) 25 := away (by decide)
  have width : (Script.payToPubKeyHashScript hash).length ≤ 25 := by
    have plus : (lockAt 25).toNat = (lockAt 0).toNat + 25 := by decide
    exact (Nat.add_left_cancel (h.code.1.symm.trans plus)).le
  exact ⟨image, h.nested frame, same.saved h.saved, (frame _ _ (away (by decide))).trans h.guard,
    (frame _ _ (away (by decide))).trans h.version,
    (frame _ _ (away (by decide))).trans h.length,
    h.code.after fun _ hi => frame.byte apart (hi.trans_le width)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

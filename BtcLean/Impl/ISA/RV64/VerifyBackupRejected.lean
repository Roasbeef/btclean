import BtcLean.Impl.ISA.RV64.VerifyBackupUnwind
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureReturn

/-!
  # The public RV64 return on a P2PKH commitment mismatch

  EQUALVERIFY leaves the original pair and a null Boolean on the
  active stack. The verifier releases the conditional P2SH copy,
  frees the allocated prefix, skips the null slot and checks its guard.

  Checked claims:
  * Both selector values release the two active items and their four-slot array.
  * The linked RET restores the caller and returns zero with error 11.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

open KeyHash (HandlerHistory Decided AfterPair)
open Core.SequencePool (headers)
open VerifySequenceFixture (kept releases)
open Tokenizer (Keeps)

/-- The actual saved and active stack releases precede the checked
RET with the original caller restored, verdict zero and script error 11. -/
def Rejected (flags : Flags) (left right : List UInt8) (ptr address array : Word)
    (out result : State) : Prop :=
  ∃ start back, Unwind flags left right out start ∧
    StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, left), (address, right)] start back ∧
    Returns permissions back (fun w => w = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 11 ∧
    Keeps live out.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- For either P2SH selector a mismatch returns false with error 11,
after releasing the saved and active items and restoring the caller. -/
theorem Mismatch.finish (failure : Mismatch flags hash left right s v out)
    (run : Decided hash left right ptr address array u v)
    (pair : AfterPair hash left right ptr address array u (lockingFrame flags s w))
    (origin : HandlerHistory sig hash left right ptr address array fresh z)
    (sa : left.length ≤ 520) (kb : right.length ≤ 520)
    (size : hash.length = 20) (different : Hash160.hash160 right ≠ hash) :
    ∃ result, Rejected flags left right ptr address array out result := by
  have arr := (origin.reuse sa kb).1
  subst array
  obtain ⟨env, start, path, entry, leave, mem⟩ := failure.unwind size
  have ⟨_, _, _, _, _, _, status, written⟩ := failure
  have empty := run.nullHeader written different
  have err : Span live 0x4000 4 := kept (by decide)
  have stack : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have head : Core.Output.Header out.mem (sp + 56) (headers 4)
      (headers 4 + 72) (headers 4 + 96) := by
    rw [written]
    exact (run.header pair).after fun i hi => (stack.field i 8 hi).read_store ..
  have original : Eval.Payload.Appended permissions lockLive out.mem (headers 4) 4
      [(ptr, left), (address, right)] := by
    rw [written]
    exact run.prefixWith pair origin sa kb err (away (by decide))
  rw [← mem] at env head empty original
  obtain ⟨items, owned, slots⟩ := original
  have safe := StackItems.restrictFresh slots (fun _ => StackItems.mono moreLive)
  obtain ⟨back, drop, before, result, trace, ret, step, link, restore, no, same⟩ :=
    finishStackNullFrom (items := [(ptr, left), (address, right)]) (capacity := 4)
      (array := headers 4) (response := respond) env entry leave head empty
      (by simp) (by simp) safe (owned.restrict moreLive) items (releases _ _ _ _)
  rw [mem] at same
  refine ⟨result, start, back, path, drop, ⟨before, result, trace, ret, step, rfl⟩,
    link, restore, no, ?_, same⟩
  rw [same.read err]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

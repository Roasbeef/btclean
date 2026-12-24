import BtcLean.Impl.ISA.RV64.VerifyKeyHashBadKey
import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReads

/-!
  # Preservation from the first helper call through the checker

  Both encoding calls and the checker reuse disjoint parts of the
  same scratch area at different times. Each checked return also
  restores the original global and thread pointers.

  Checked claims:
  * The complete false path preserves the interpreter outside the scratch area.
  * The fixed registers still hold their original values.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

/-- A nested encoding or checker call inside the retired scanner frame
does not change any other read of the interpreter. -/
theorem HelperReads.nested {last : Memory} (h : HelperReads m heap)
    (step : Framed heap last deleteScratch 336) : HelperReads m last :=
  fun a k gap buf => (step a k (gap.storeField 0 336 (by decide))).trans (h a k gap buf)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- From the first helper call to the false return, the two fixed
registers never change and all client writes are in the helper scratch
or its designated temporary allocation. -/
theorem BadKey.preserved (h : BadKey hash signature key ptr address array s t u)
    (bound : signature.length ≤ 520) :
    VectorAtSigCall hash signature key ptr address array s t ∧
    HelperReads t.mem u.mem ∧ GlobalRegs t.regs u.regs := by
  obtain ⟨w, check, _, restore, frame⟩ := h.path
  obtain ⟨a, v, entry, enc, _, mem, fixed⟩ := check.path
  obtain ⟨call, reads, globals⟩ := entry.preserved bound
  have before : HelperReads t.mem w.mem := mem.symm ▸ reads.nested enc.frame
  exact ⟨call, before.nested (checkerInside frame),
    ((globals.trans enc.globals).trans fixed).trans (GlobalRegs.of_restored restore)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

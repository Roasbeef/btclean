import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultDelete

/-!
  # The linked public return after the checker

  The original caller resumes with EVAL_FALSE for a failed test,
  WITNESS_UNEXPECTED for a successful test with a forbidden witness,
  and zero on acceptance. The checked RET restores the original caller.

  Checked claims:
  * The checker Boolean reaches the public return through both destructors.
  * The public return includes the exact status and preserved caller fields.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req start main : State} {code : Word} {yes empty : Bool}

variable {m : Memory}

variable {d r y out : State} {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- One verifier return leads to the checked interpreter and
VerifyScript returns with the same signature, key, flags and original frame. -/
def VerifiedReturn [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word)
    (origin target u z out : State) (ok yes : Bool) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ done t main back,
    VerifiedExit flags hash signature key ptr address array origin target u z done ok ∧
    VerifiedEval flags hash signature key ptr address array origin target u z done t ok ∧
    DataAllocation (resultRegion array) permissions (reader 20) 20 ∧
    VerifiedRoute flags signature key array t main (pushStatus ok yes) yes ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      (verifiedPayloads ok) main back ∧
    Returns permissions back (· = out) ∧
    Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 (pushStatus ok yes) yes out

/-- The final checked RET restores the original public caller.
RAX reports the decision and the status field reports the corresponding code. -/
theorem VerifiedReturn.result [Core.CallerMemory (BitVec 64)]
    (h : VerifiedReturn flags hash signature key ptr address origin target u z out ok yes) :
    out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) out.regs ∧
      out.regs 0 = Verify.answer yes ∧
      (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = (pushStatus ok yes).truncate 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, pc, tls, regs, value, status, _⟩ := h
  exact ⟨pc, tls, regs, value, status (by change registers 9 ≠ 0; decide)⟩

/-- Each verifier response returns through the selected locking
invocation and both stack releases. Only an enabled witness test
can turn a successful signature test into a rejection. -/
theorem MethodDigest.publicReturn
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (returned : VerifierResult y z ok) (size : hash.length = 20)
    (limit : signature.length ≤ 520) (good : Spend.HasKeyShape key)
    (valid : flags.witness = true → flags.p2sh = true) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    EqualAt hash (Core.SequencePool.headers 4) items loop earlier target →
    ∃ out, VerifiedReturn flags hash signature key ptr address origin target u z out ok
      (ok && (!flags.witness || (tx.inputWitness i).isEmpty)) := by
  intro supplied equal
  obtain ⟨_, checker⟩ := h.resultReturn returned size limit good
  obtain ⟨done, exit⟩ := checker.leave size
  obtain ⟨_, item⟩ := exit.publish equal size
  obtain ⟨eval, choice⟩ := item.exit size
  obtain ⟨main, path⟩ :=
    verifiedRoute (image tx.body i coin) (tx.inputWitness i).isEmpty size valid choice
  obtain ⟨back, deleted, before, out, trace, dec, step, link, tls, restored, result, same⟩ :=
    choice.deleteMain path
  refine ⟨out, done, eval, main, back, exit, choice, exit.readerSpace, path, deleted,
    ⟨before, out, trace, dec, step, rfl⟩, link, tls.trans path.2.2.1.tls, restored, result,
    ?_, ?_⟩
  · intro nz
    rw [show flagRegisters flags 9 = registers 9 from rfl,
      same _ _ (held (a := registers 9) (by decide))
      ((statusSlot nz).2.flip.storeField 1864 104 (by decide))]
    exact path.2.2.2.status statusSlot nz
  intro a k area outside
  exact (same a k area (outside.1.storeField 1864 104 (by decide))).trans
    (path.2.2.2.preserved a k outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

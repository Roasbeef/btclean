import BtcLean.Impl.ISA.X86.VerifyUnlockTrueFinish
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerFinish

/-!
  # Both x86-64 P2PKH public returns after ECDSA

  A successful verification installs an owned byte. Failure installs
  an empty vector. Both use the original checker return and Script
  truth test before releasing the physical stack allocation.

  Checked claims:
  * The checker verdict reaches the same public caller with the matching status.
  * The service response and the original interpreter operands determine that verdict.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open Core.SequencePool (payload)
open Core.StackItems (Items)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array fresh : Word}
  {v u out done call atResult : State} {copy : CheckerCopy} {deep : Bool} {ok : Bool}

/-- The true path owns one byte at destruction. The empty false
item bypasses the payload delete. Both paths free four header slots. -/
def resultItems (ok : Bool) : Items :=
  if ok then [(payload 2, [1])] else []

/-- A true byte and an empty false vector each reach the linked
outer interpreter return with their own memory and allocations. -/
def PairEval [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (v u r : State) (copy : CheckerCopy) (ok : Bool)
    (deep : Bool := false) : Prop :=
  if ok then ∃ done, TrueEval hash signature key ptr address array v u done r copy deep
  else FalseEval hash signature key ptr address array v u r copy deep

/-- The selected stack result survives the corresponding payload and
array release path, which ends in a checked return to the original caller. -/
def PairReturn [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (v u out : State) (copy : CheckerCopy) (ok : Bool)
    (deep : Bool := false) : Prop :=
  ∃ r s back, PairEval hash signature key ptr address array v u r copy ok deep ∧
    CheckedTrace permissions r s ∧ s.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4
      (resultItems ok) s back ∧ Returns permissions back (· = out) ∧
    Decided registers live r.mem sp 0x6000 0x5000 (if ok then 0 else 2) ok out

/-- Either public path reaches the actual caller with the selected RAX
and the exact 32-bit error code. -/
theorem PairReturn.result [supplied : Core.CallerMemory (BitVec 64)]
    (h : PairReturn hash signature key ptr address array v u out copy ok deep) :
    out.pc = 0x5000 ∧ out.regs 0 = answer ok ∧
      (readLE out.mem (registers 9) 4).truncate 32 = (if ok then 0 else 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, result⟩ := h
  refine ⟨result.1, result.2.2.2.1, ?_⟩
  rw [result.2.2.2.2.1 (by decide)]
  cases ok <;> rfl

/-- Both helper returns lead to an actual public verdict after the
respective checked pushes, interpreter returns and destructor calls. -/
theorem CheckerExit.publicResult [supplied : Core.CallerMemory (BitVec 64)]
    (h : CheckerExit hash signature key ptr address array v u done copy ok deep)
    (equal : AtEqualVerify hash signature key ptr address array fresh call atResult v)
    (size : hash.length = 20) :
    ∃ out, PairReturn hash signature key ptr address array v u out copy ok deep := by
  cases ok
  · obtain ⟨_, consumed⟩ := h.consume size
    obtain ⟨_, checked⟩ := consumed.checked equal size
    obtain ⟨r, eval⟩ := checked.exit size
    obtain ⟨s, back, path, pc, deleted, before, out, trace, dec, step, answer⟩ :=
      eval.finish size
    exact ⟨out, r, s, back, eval, path, pc, deleted, ⟨before, out, trace, dec, step, rfl⟩,
      answer⟩
  obtain ⟨_, checked⟩ := h.depthTrue equal size
  obtain ⟨r, eval⟩ := checked.exit size
  obtain ⟨s, back, path, pc, deleted, before, out, trace, dec, step, answer⟩ :=
    eval.finish size
  exact ⟨out, r, s, back, ⟨done, eval⟩, path, pc, deleted, ⟨before, out, trace, dec, step, rfl⟩,
    answer⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

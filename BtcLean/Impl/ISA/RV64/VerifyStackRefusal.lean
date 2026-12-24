import BtcLean.Impl.ISA.RV64.VerifyStackArrive

/-!
  # The helper's refusal of a signature encoding

  With BIP66 active the helper refuses a signature that is not strict DER.
  It writes the error and returns zero. The interpreter still holds both
  operands.

  Checked claims:
  * The interpreter's frame and the verifier's state are intact.
  * Both operands and the array keep their storage.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open SequencePool (headers reader signatureBuffer Earlier)
open StackItems (Items)
open Eval.Dup (LoopRegs)
open Eval.Payload.Sequence (Position protect)
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept)
open KeyHash (StackRoom ScriptImage SignatureStore DeleteAt releaseReaderFrom)
open Flagged (registers)

set_option maxRecDepth 65536

variable {m heap : Memory} {c t w out : State} {sig pk signature key : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array p q : Word} {capacity index cap : Nat}
  {items : Items} {empty : Bool}

/-- From the dispatch to the refusal every read outside the interpreter's
scratch slots, the helper's memory and the status keeps its value. -/
def RefusalReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1648 a k → DisjointRead (child sp + 72) 8 a k →
    DisjointRead (child sp + 202) 1 a k → DisjointRead signatureBuffer 0x300000 a k →
    DisjointRead 0x4000 4 a k → readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state after the helper's return with a refusal. -/
structure Refusal (script : List UInt8) (c w : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : w.pc = coreRV64EvalScriptBase + 7352
  /-- The helper reports a failure. -/
  failed : w.regs 10 = 0
  /-- The interpreter's registers are intact. -/
  loop : LoopRegs c.regs w.regs
  /-- All other memory is intact. -/
  reads : RefusalReads c.mem w.mem
  /-- The status names the DER error. -/
  status : (readLE w.mem 0x4000 4).truncate 32 = 23
  /-- The linked image is intact. -/
  image : ScriptImage script w.mem

/-- The refusal leaves the untouched addresses alone. -/
theorem Refusal.untouched (h : Refusal pk c w) {a : Word} {k : Nat} (safe : Untouched a k) :
    readLE w.mem a k = readLE c.mem a k := by
  unfold Untouched at safe
  have one : (child sp + 72).toNat = 0x76a8 := rfl
  have three : (child sp + 202).toNat = 0x772a := rfl
  have five : (0x7000 : Word).toNat = 0x7000 := rfl
  have seven : signatureBuffer.toNat = 0x4600000 := rfl
  have eight : (0x4000 : Word).toNat = 0x4000 := rfl
  exact h.reads a k (away (by omega)) (away (by omega)) (away (by omega)) (away (by omega))
    (away (by omega))

variable [room : StackRoom (BitVec 64)]

/-- The refusal leaves both operands and the array in place. -/
theorem Refusal.store (refused : Refusal pk c w)
    (old : SignatureStore c.mem signature key p q (headers room.slots))
    (early : Earlier live [(p, signature), (q, key)]) :
    SignatureStore w.mem signature key p q (headers room.slots) := by
  have own : BtcLean.Impl.ISA.Barrier.Private
      (protect live [(p, signature), (q, key)] (headers room.slots) room.slots)
      signatureBuffer 0x300000 := by
    apply EngineWitness.interval (by decide)
    intro x lo _ taken
    have below := early.belowReader (by simp) room.few x taken
    change 0x4600000 ≤ x.toNat at lo
    omega
  refine old.after (fun i hi => ?_) fun a k span sep => ?_
  · have gap {b : Word} {n : Nat} (safe : DisjointRead b n (sp + 56) 24) := safe.field i 8 hi
    exact refused.reads _ _ (gap (away (by decide))) (gap (away (by decide)))
      (gap (away (by decide))) (gap (away (by decide))) (gap (away (by decide)))
  exact refused.reads _ _ (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide)))
    (sep _ _ (kept (by decide))) (own.apart span) (sep _ _ (kept (by decide)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

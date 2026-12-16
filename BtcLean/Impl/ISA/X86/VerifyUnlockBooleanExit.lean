import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanFailure

/-!
  # The linked interpreter rejects the mismatching key hash

  The reader release leaves the previously saved register frame
  in place. The checked guard comparison and six pops reach the
  actual VerifyScript caller with the false result.

  Checked claims:
  * Every mismatching comparison reports status 11 and returns
    through the +523 interpreter link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (readLE_store32)
variable {t : State}

/-- A failed interpreter call includes the reached delete,
the physical RET, the original status and the concrete caller. -/
def EqualFailure (array ptr address : Word) (signature key : List UInt8)
    (t endAt : State) : Prop :=
  (∃ back, Eval.Payload.ViaDelete permissions
      (occupied live array 4 [(ptr, signature), (address, key)]) respond
      coreAMD64EvalScriptBase sp (reader 20) 20 t back ∧
      Returns permissions back (· = endAt)) ∧
  (∃ s, EvalCall coreAMD64VerifyScriptBase sp 0x6000 registers 523 (registers 6) 2304 s ∧
    GetOp.Restored s.regs endAt.regs) ∧
  endAt.pc = coreAMD64VerifyScriptBase + 523 ∧ endAt.fsBase = 0x6000 ∧
  endAt.regs 0 = 0 ∧ endAt.mem = failedMemory t.mem ∧
  (readLE endAt.mem (registers 9) 4).truncate 32 = 11

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The mismatching key returns to VerifyScript with the
EQUALVERIFY error, via the reader cleanup and checked RET. -/
theorem BooleanResult.fail
    (h : BooleanResult hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (wrong : Hash160.hash160 key ≠ hash) :
    ∃ endAt, EqualFailure array ptr address signature key t endAt := by
  obtain ⟨back, via, pc, tls, bp, no, mem⟩ := h.release handler size wrong
  obtain ⟨_, image, _⟩ := handler.loaded size h.reads
  have kept : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript back.mem := by
    rw [mem]
    exact externalCode (fun _ _ safe => failedRead _ (safe.2.storeField 4096 8 (by decide))
      (safe.1.2.2.2 (by decide))) image
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel))
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped kept 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code run
  obtain ⟨s, start, retained, _⟩ := h.caller.failed.2.2
  rw [← mem] at retained
  have ret := Eval.retireAfter (f := back.flags) (regs := back.regs) false code
    (readable (by decide)) start.2.2.1 retained bp no run
  rw [← pc, ← tls] at ret
  obtain ⟨before, endAt, path, dec, step, site, thread, restore, result, same⟩ := ret
  refine ⟨endAt, ⟨back, via, before, endAt, path, dec, step, rfl⟩, ⟨s, start, restore⟩,
    site, thread.trans tls, result, same.trans mem, ?_⟩
  have gap : DisjointRead (sp - 8) 8 (registers 9) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [same, mem, failedMemory, gap.read_store, readLE_store32]
  rfl

/-- Every admissible comparison response on a mismatching
key hash gives the same failed EvalScript return at VerifyScript
+523, with EQUALVERIFY status and the two original payloads. -/
theorem failComparison {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (wrong : Hash160.hash160 key.data ≠ hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ t endAt,
        BooleanResult hash signature.data key.data array ptr address target u t ∧
        EqualFailure array ptr address signature.data key.data t endAt) := by
  apply (placeBoolean seq pk size).extend
  intro array ptr address fresh call result target invoked out u site _
  rintro ⟨t, test⟩
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  obtain ⟨endAt, done⟩ := test.fail handler size wrong
  exact ⟨t, endAt, test, done⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureFields
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReaderEpilogue

/-!
  # RV64 locking interpreter failure

  The live comparison bit distinguishes EQUALVERIFY failure before
  any signature call. The reader still owns its twenty-byte array.

  Checked claims:
  * A mismatch returns zero to the locking caller with code 11.
  * Both prologues and the linked release and return remain in the result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A real interpreter return following status 11 and the reader
delete. The reached caller and the resulting memory remain explicit. -/
def EqualFailure (hash : List UInt8) (t out : State) : Prop :=
  (∃ start back, CheckedTrace permissions t start ∧
    start.pc = coreRV64EvalScriptBase + 538 ∧
    DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) start back ∧
    Returns permissions back (fun u => u = out)) ∧
  out.pc = coreRV64VerifyScriptBase + 328 ∧ out.regs 10 = 0 ∧
  (∃ r, Caller r out.mem ∧ GetOp.Restored r out.regs) ∧ ImageAt hash out.mem ∧
  (readLE out.mem 0x4000 4).truncate 32 = 11 ∧ out.mem = storeLE 4 t.mem 0x4000 11

/-- A mismatching hash follows the error block and releases the
reader. It returns false to the original verifier with code 11. -/
theorem Decided.failure
    (run : Decided hash signature key ptr address array s t)
    (pair : AfterPair hash signature key ptr address array s)
    (size : hash.length = 20) (different : Hash160.hash160 key ≠ hash) :
    ∃ out, EqualFailure hash t out := by
  obtain ⟨r, _, _, caller, regs⟩ := run.caller pair
  obtain ⟨first, last, vec⟩ := run.fields pair
  obtain ⟨_, entry, _, bit, _, _, image, _⟩ := run
  rw [decide_eq_false different] at entry bit
  change t.pc = coreRV64EvalScriptBase + 15818 at entry
  obtain ⟨u, args, rfl⟩ := caller.call
  obtain ⟨_, link, _, _, _, _, _, _, err, _⟩ := args
  obtain ⟨top, gp, tp, _, _, status⟩ := regs.1
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, path, loc, stack, global, thread, failed, empty, stop, mem⟩ :=
    reportFailure mapped ex top (status.trans err) bit first last
  rw [← entry] at path
  have current := image.trace path
  have now : Caller u.regs a.mem := mem.symm ▸ caller.status 11
  have head : Core.Output.Header a.mem (child sp + 312) (reader 20) (reader 20)
      (reader 20 + 20) := by
    rw [mem]
    have gap : DisjointRead 0x4000 4 (child sp + 312) 24 := away (by decide)
    exact vec.after fun i hi => (gap.field i 8 hi).read_store ..
  obtain ⟨back, drop, prior, out, run, ret, step, pc, restore, no, same⟩ :=
    now.releaseReader current size loc stack (global.trans gp) (thread.trans tp) empty stop head
  have loaded := (drop.image current).trace (run.tail step)
  refine ⟨out, ⟨a, back, path, loc, drop, prior, out, run, ret, step, rfl⟩,
    pc.trans link, no.trans failed, ⟨u.regs, same.symm ▸ now, restore⟩, loaded, ?_,
    same.trans mem⟩
  rw [same, mem, readLE_store32]
  rfl

/-- On every mismatching pair of unlocking pushes, all allowed
service replies lead to the locking interpreter's false return. -/
theorem failComparison {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ t out, Decided hash signature.data key.data ptr address array s t ∧
          EqualFailure hash t out) := by
  apply (branchCaller seq pk size).extend
  rintro ptr address array fresh out z call t s _ _ _ _ _ _ run ⟨v, tested, _⟩
  obtain ⟨back, failure⟩ := tested.failure run.2.1 size different
  exact ⟨v, back, tested, failure⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

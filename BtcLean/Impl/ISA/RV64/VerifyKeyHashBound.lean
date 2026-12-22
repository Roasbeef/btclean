import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignature

/-!
  # Locking arguments at the RV64 Core signature call

  The interpreter has saved the original locking arguments through four
  hash calls, stack growth, comparison and deletion of the Boolean.
  The fixture names the checker by address. Its object and transaction
  still need to be represented.

  Checked claims:
  * The helper sees both full payloads, a 25-byte range and base version zero.
  * The execution record, flags and checker come from the second EvalScript call.
  * The service contracts admit such a call for every matching pair.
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

/-- The real helper call takes the whole locking script, its execution record,
the selected flags, the fixture checker pointer and the base signature version. -/
def SigContext (t : State) (flags : Word := 0) : Prop :=
  t.regs 12 = 0x10000 ∧ t.regs 13 = 0x10000 + 25 ∧ t.regs 14 = sp + 344 ∧
  t.regs 15 = flags ∧ t.regs 16 = 0x4800 ∧ t.regs 17 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call registers contain the locking arguments of the original verifier. -/
theorem AtSigCall.bind {ctx : LoopFrame}
    (h : AtSigCall hash signature key ptr address array s t ctx) :
    SigContext t ctx.flags := by
  have state := h.entry.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, start, flags, record, checker⟩ := state.control
  obtain ⟨_, _, _, _, ⟨_, _, a, b, c, d⟩, stop, version, _⟩ := h.args
  exact ⟨a.trans start, stop, b.trans record, c.trans flags, d.trans checker,
    version.trans state.baseVersion⟩

/-- The same reached helper receives both original vectors and the verifier's
locking arguments for every permitted choice of hash scratch memory and comparison reply. -/
theorem reachBoundSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        SigOperands signature.data key.data ptr address t ∧ SigContext t) := by
  apply (reachSigCall seq pk size matchKey).extend
  rintro ptr address array s _ ⟨t, call, args⟩
  exact ⟨t, call, args, call.bind⟩

/-- The hash and comparison contracts admit a run to the continuation. -/
theorem CheckSigThrough.witness {P : Word → Word → Word → State → Prop}
    (h : CheckSigThrough sig hash signature key P) :
    ∃ ptr address array s, P ptr address array s := by
  obtain ⟨ptr, address, array, _, x, _, init⟩ := h
  obtain ⟨z, _, next⟩ := init x.mem
  obtain ⟨_, _, u, _, written⟩ := next z.mem
  obtain ⟨t, _, finish⟩ := written u.mem
  obtain ⟨_, _, _, _, _, _, ⟨reply, ok⟩, rest⟩ := finish t.mem
  obtain ⟨_, _, _, _, s, _, _, _, _, post⟩ := rest reply ok
  exact ⟨ptr, address, array, s, post⟩

/-- Every matching input admits a call with both original vectors and all
the locking arguments, without requiring any service reply as a hypothesis. -/
theorem existsBoundSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s t,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      SigOperands signature.data key.data ptr address t ∧ SigContext t :=
  (reachBoundSigCall seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

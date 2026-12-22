import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigCall

/-!
  # Pass both original items to the RV64 signature helper

  The helper can update the initialized output byte. Each
  input is a C++ vector with its own header and allocation. The same
  memory must contain both payloads and the loaded code.

  Checked claims:
  * Both arguments are disjoint and recover the original selected bytes.
  * Every successful comparison reaches the actual helper call.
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

/-- At EvalChecksig the register arguments point to readable,
nonoverlapping signature and key vectors from the unlocking script. -/
def SigOperands (signature key : List UInt8) (ptr address : Word) (t : State) : Prop :=
  Span permissions.readable (t.regs 10) 24 ∧ Span permissions.readable (t.regs 11) 24 ∧
  Core.Output.Holds t.mem (t.regs 10) ptr (ptr + word signature.length) signature ∧
  Core.Output.Holds t.mem (t.regs 11) address (address + word key.length) key ∧
  Span permissions.readable ptr signature.length ∧ Span permissions.readable address key.length ∧
  DisjointRead ptr signature.length address key.length

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call's two argument registers select the original signature
and key in separate readable allocations. -/
theorem AtSigCall.operands {ctx : LoopFrame}
    (h : AtSigCall hash signature key ptr address array s t ctx) :
    SigOperands signature key ptr address t := by
  obtain ⟨contents, owned, slots⟩ := h.active.store.contents
  have sig := owned.head.2
  have pub := owned.tail.head.2
  have args := h.args.2.2.2.2.1
  unfold SigOperands
  rw [args.1, args.2.1]
  exact ⟨by simpa using slots.1.2.1.field 0 24 (by decide), slots.1.2.1.field 24 24 (by decide),
    contents.head, contents.tail.head, sig.1.2.1, pub.1.2.1,
    sig.apart (owned.tail.span (by simp))⟩

/-- For every matching pair of unlocking pushes, the actual call
to the pinned helper passes both vectors with all their original bytes. -/
theorem reachSigCall {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        SigOperands signature.data key.data ptr address t) := by
  apply (reachCheckSig seq pk size matchKey).extend
  intro ptr address array s entry _
  obtain ⟨t, call⟩ := entry.invoke size
  exact ⟨t, call, call.operands⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

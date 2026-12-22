import BtcLean.Impl.ISA.RV64.VerifyKeyHashPass

/-!
  # Reach CHECKSIG in the linked RV64 Core interpreter

  A matching commitment leaves exactly one byte unread. The next
  iteration performs the final token read and dispatches through the
  loaded table for the fourth non-push operation.

  Checked claims:
  * The opcode at byte 24 selects the handler at offset 2240.
  * The original signature and key occupy the two argument slots.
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

/-- Reading the final byte after the comparison charges CHECKSIG
and reaches its actual handler with both original items. -/
theorem EqualSuccess.enter {ctx : LoopFrame}
    (h : EqualSuccess hash signature key ptr address array t v ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions v
      (fun z => Entered hash [(ptr, signature), (address, key)] array 4 4
        (0x10000 + 25) 172 2240 z ctx) := by
  obtain ⟨_, pc, state⟩ := h
  have suffix : Core.ScriptRange v.mem (0x10000 + 24) (0x10000 + 25) [172] :=
    (state.image.suffix size).drop (k := 1) (by decide)
  obtain ⟨u, path, site, mem, next⟩ := state.advance pc size (by decide) suffix
  rw [← mem] at suffix
  obtain ⟨z, steps, entry⟩ :=
    next.enter site size suffix (by decide) rfl (by decide) (by decide)
      (by unfold Eval.CopiesOpcode; decide) (by decide) (fun _ => access (by decide))
  rw [show Eval.opcodeOffset 172 3 = 2240 from by decide +kernel] at entry
  exact ⟨z, path.trans steps, entry⟩

/-- A successful comparison joins the next proof at CHECKSIG, keeping
the same caller, active stack and checked path from the two pushes. -/
def CheckSigThrough (sig hash signature key : List UInt8)
    (next : Word → Word → Word → State → Prop) : Prop :=
  OperandsThrough sig hash signature key fun ptr address array _ _ s =>
    ∃ t v z, Decided hash signature key ptr address array s t ∧
      EqualSuccess hash signature key ptr address array t v ∧ CheckedTrace permissions v z ∧
      Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 z ∧
      next ptr address array z

/-- Both selected pushes reach CHECKSIG after any admitted reply
to a matching comparison, with the locking script fully read. -/
theorem reachCheckSig {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ _ _ => True) := by
  apply (passComparison seq pk size matchKey).extend
  rintro ptr address array fresh out z call w s _ _ _ _ _ _ _ ⟨t, v, test, success⟩
  obtain ⟨a, path, entry⟩ := success.enter size
  exact ⟨t, v, a, test, success, path, entry, trivial⟩

/-- Any checked continuation at CHECKSIG can strengthen the end of
this execution without changing its earlier service replies. -/
theorem CheckSigThrough.extend {P Q : Word → Word → Word → State → Prop}
    (h : CheckSigThrough sig hash signature key P)
    (step : ∀ {ptr address array z},
      Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 z →
      P ptr address array z → Q ptr address array z) :
    CheckSigThrough sig hash signature key Q := by
  apply OperandsThrough.extend h
  rintro ptr address array fresh out z call w s _ _ _ _ _ _ _ ⟨t, v, a, test, pass, path, atA, q⟩
  exact ⟨t, v, a, test, pass, path, atA, step atA q⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

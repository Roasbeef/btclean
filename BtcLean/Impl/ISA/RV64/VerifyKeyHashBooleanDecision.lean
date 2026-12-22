import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanBranch

/-!
  # Core’s RV64 decision after EQUALVERIFY

  The branch must use the concrete bit that was loaded from the
  memcmp response. No new premise describes the outcome.

  Checked claims:
  * Every allowed response reaches the corresponding popstack call or error block.
  * Both routes retain the complete preparation and memory update.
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

/-- The actual branch destination, stack effect and preserved
registers after testing the published result of EQUALVERIFY. -/
def Decided (hash signature key : List UInt8) (ptr address array : Word) (s t : State) : Prop :=
  let bit := decide (Hash160.hash160 key = hash)
  (∃ v, Filled hash signature key ptr address array s v ∧ CheckedTrace permissions v t) ∧
  t.pc = decisionTarget bit ∧
  (bit = true → t.regs 1 = coreRV64EvalScriptBase + 6442 ∧ t.regs 10 = sp + 56) ∧
  t.regs 8 = booleanLength bit ∧ t.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  LoopRegs s.regs t.regs ∧ ImageAt hash t.mem ∧
  t.mem = commitBoolean (filledBoolean s.mem bit) bit

/-- Core tests the same saved bit after publishing the Boolean.
This leads either to the error block or to the linked popstack. -/
theorem Filled.branch {ctx : LoopFrame}
    (run : Filled hash signature key ptr address array s v)
    (pair : AfterPair hash signature key ptr address array s ctx) (size : hash.length = 20) :
    ∃ t, Decided hash signature key ptr address array s t := by
  obtain ⟨last, code⟩ := run.fields pair
  have ⟨_, pc, dst, len, slot, bit, inv, kept, image, mem⟩ := run
  obtain ⟨_, _, _, _, _, state⟩ := pair
  obtain ⟨_, obj, _, regs⟩ := state.regs
  have top := (kept 2 (by decide)).trans regs.1.1
  have head := (kept 9 (by decide)).trans (regs.1.2.2.2.1.trans obj)
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨w, start, site, check, saved, after⟩ :=
    commitResult mapped ex top head dst len slot last code
  rw [← pc] at start
  have current := image.trace start
  obtain ⟨t, finish, target, link, flag, keep, heap⟩ :=
    branchResult (current.interpreter size).1 ex ((saved.1 9 (by decide)).trans head)
      (check.trans bit)
  rw [← site] at finish
  have held := saved.trans keep
  refine ⟨t, ⟨v, run, start.trans finish⟩, target, link,
    flag.trans (check.trans bit), held.2.trans inv,
    fun j hj => (held.1 j hj).trans (kept j hj), current.trace finish, ?_⟩
  rw [heap, after, mem]

/-- For every pair of unlocking pushes and all admissible replies,
Core calls popstack exactly on a key-hash match and otherwise
reaches the EQUALVERIFY error block. -/
theorem branchBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ t, Decided hash signature.data key.data ptr address array s t) := by
  apply (fillBoolean seq pk size).extend
  rintro ptr address array fresh out z call t s _ _ _ _ _ _ run ⟨v, copy⟩
  exact copy.branch run.2.1 size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

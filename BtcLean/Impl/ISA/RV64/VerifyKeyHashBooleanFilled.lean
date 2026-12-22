import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanCopy

/-!
  # Core’s RV64 EQUALVERIFY result buffer

  The next write publishes the result. Keep the complete preparation
  and both copy branches so later proofs can follow the linked execution.

  Checked claims:
  * Both routes reach the end-pointer updates with the original depth multiplier.
  * The initialized Boolean byte is copied exactly when the hashes match.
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

/-- Memory after clearing the slot, initializing its pointers and
copying the Boolean data, before publishing its new end. -/
def filledBoolean (m : Memory) (bit : Bool) : Memory :=
  copiedBoolean (installedBoolean (clearedBoolean m bit) bit) bit

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked Boolean copy retains the interpreter registers,
the stack-depth multiplier, and the selected destination and size. -/
def Filled (hash signature key : List UInt8) (ptr address array : Word) (s v : State) : Prop :=
  let bit := decide (Hash160.hash160 key = hash)
  (∃ u, PreparedBoolean hash signature key ptr address array s u ∧
    CheckedTrace permissions u v) ∧
  v.pc = coreRV64EvalScriptBase + 6408 ∧ v.regs 15 = booleanDestination bit ∧
  v.regs 26 = booleanLength bit ∧ v.regs 25 = headers 4 + 48 ∧
  v.regs 8 = booleanLength bit ∧ v.regs 20 = 0xaaaaaaaaaaaaaaab ∧
  LoopRegs s.regs v.regs ∧ ImageAt hash v.mem ∧ v.mem = filledBoolean s.mem bit

/-- Either preparation path installs the allocated or null
pointers, performs the checked short copy and reaches publication. -/
theorem PreparedBoolean.fill {ctx : LoopFrame}
    (prepared : PreparedBoolean hash signature key ptr address array s u)
    (pair : AfterPair hash signature key ptr address array s ctx) (size : hash.length = 20) :
    ∃ v, Filled hash signature key ptr address array s v := by
  let bit := decide (Hash160.hash160 key = hash)
  obtain ⟨_, _, inv, _, _, state⟩ := pair
  obtain ⟨_, _, _, regs⟩ := state.regs
  have ⟨_, ⟨_, _, ready⟩, loaded, fixed, mem, saved⟩ := prepared
  obtain ⟨_, dest, slot, source, choice, _⟩ := ready
  have target : u.pc = coreRV64EvalScriptBase + (if bit then 6354 else 6356) ∧
      (if bit then u.regs 10 else u.regs 15) = booleanDestination bit := by
    change (if bit then _ else _) at dest
    by_cases h : bit = true <;>
      simpa only [booleanDestination, h, Bool.false_eq_true, ↓reduceIte] using dest
  obtain ⟨mapped, ex⟩ := loaded.interpreter size
  obtain ⟨w, start, pc, dst, src, one, length, pos, check, frame, written⟩ :=
    installBoolean mapped ex ((fixed.1 2 (by decide)).trans regs.1.1)
      slot source target.2 saved (loaded.boolean size bit)
  rw [← target.1] at start
  have current := loaded.trace start
  obtain ⟨v, stop, endPc, result, len, atSlot, same, keep, effect⟩ :=
    copyBoolean (current.interpreter size).1 ex dst src one length (current.trueByte size)
  rw [← pc] at stop
  have held := fixed.trans (frame.trans keep)
  refine ⟨v, ⟨u, prepared, start.trans stop⟩, endPc, result, len, atSlot.trans pos,
    same.trans (check.trans choice), held.2.trans inv, held.1, current.trace stop, ?_⟩
  rw [effect, written, mem]
  rfl

/-- For all permitted runtime replies, both hash outcomes reach
the result publication with the same checked depth multiplier. -/
theorem fillBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    OperandsThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array _ _ s =>
        ∃ v, Filled hash signature.data key.data ptr address array s v) := by
  apply (prepareBoolean seq pk size).extend
  rintro ptr address array fresh out z call t s _ _ _ _ _ _ run ⟨u, prepared⟩
  exact prepared.fill run.2.1 size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

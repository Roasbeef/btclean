import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanRequest

/-!
  # RV64 Boolean length from the original hash comparison

  Both delete returns feed the same loaded branch and the
  new slot still belongs to the original array.

  Checked claims:
  * The branch and saved length agree with equality of the original operands.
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

/-- The common choice point keeps the linked code, saved length,
selected source, destination slot and original interpreter state. -/
def Choice (bit : Bool) (s t : State) : Prop :=
  CheckedTrace permissions s t ∧
  t.pc = (if bit then coreRV64EvalScriptBase + 6336 else coreRV64EvalScriptBase + 6332) ∧
  t.regs 13 = booleanLength bit ∧ t.regs 25 = headers 4 + 48 ∧
  t.regs 26 = booleanVector bit ∧ t.regs 8 = booleanLength bit ∧
  DepthRegs s.regs t.regs ∧ t.mem = clearedBoolean s.mem bit ∧
  readLE t.mem (child sp + 120) 8 = booleanLength bit

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The result of the actual digest comparison determines the
static source, the saved length and the allocation branch. -/
theorem AfterPair.choose {ctx : LoopFrame}
    (h : AfterPair hash signature key ptr address array s ctx)
    (size : hash.length = 20) (arrayEq : array = headers 4) :
    ∃ t, Choice (decide (Hash160.hash160 key = hash)) s t := by
  subst array
  obtain ⟨pc, decision, _, _, _, state⟩ := h
  obtain ⟨_, dst, _, regs⟩ := state.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have bit : s.regs 8 = booleanLength (decide (Hash160.hash160 key = hash)) := by
    simpa only [booleanLength, decide_eq_true_eq] using decision
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨v, path, site, slot, source, keep, first, mem⟩ :=
    selectBoolean (array := headers 4) mapped ex head bit state.store.header
  rw [← pc] at path
  have loaded := state.image.trace path
  obtain ⟨t, more, target, len, dest, obj, same, second, changed⟩ :=
    clearBoolean (loaded.interpreter size).1 ex ((first.1 2 (by decide)).trans top)
      slot source (loaded.boolean size _)
  rw [← site] at more
  refine ⟨t, path.trans more, target, len, dest, obj, same.trans (keep.trans bit),
    first.trans second, ?_, ?_⟩
  · rw [changed, mem]
  rw [changed, clearedBoolean]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

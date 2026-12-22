import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig

/-!
  # Select the two signature operands in Core on RV64

  The actual stack has two vector headers. The scaled pointer difference
  and the unsigned range check select the two-argument handler.

  Checked claims:
  * The live CHECKSIG branch uses the actual header array and a 48-byte span.
  * The selector preserves all loop registers.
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

/-- Two occupied slots select the non-underflow path and the
two-element call setup, keeping the original header base in t1. -/
theorem selectSig (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56)
    (first : readLE m (sp + 56) 8 = array)
    (finish : readLE m (sp + 64) 8 = array + 48)
    (inv : Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree m) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 2240, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7310 ∧ t.regs 6 = array ∧ t.regs 15 = 48 ∧
      t.regs 20 = 0xaaaaaaaaaaaaaaab ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, head]
  refine ⟨access (by decide), access (by decide), access (by decide), ?_⟩
  change Text.Mapped (coreRV64EvalScriptBase + 0x2ab478#64) coreRV64InverseThree m at inv
  erw [finish, first, StackMove.inverse inv, BitVec.add_comm array, BitVec.add_sub_cancel]
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two headers in a reached CHECKSIG state supply both
the original stack base and the length required by the selector. -/
theorem Entered.selectSig {ctx : LoopFrame}
    (h : Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 s ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64EvalScriptBase + 7310 ∧ t.regs 6 = array ∧ t.regs 15 = 48 ∧
      t.regs 20 = 0xaaaaaaaaaaaaaaab ∧ LoopRegs s.regs t.regs ∧ t.mem = s.mem) := by
  obtain ⟨pc, _, _, _, _, state⟩ := h
  obtain ⟨_, dst, _, regs⟩ := state.regs
  obtain ⟨text, exec⟩ := state.image.interpreter size
  have path := KeyHash.selectSig text exec (regs.1.2.2.2.1.trans dst) state.store.header.1
    state.store.header.2.1 (state.image.factor size)
  rw [← pc] at path
  exact path

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

import BtcLean.Impl.ISA.RV64.VerifyKeyHashCaller
import BtcLean.Impl.ISA.RV64.EvalDupEnterHash

/-!
  # The RV64 caller at the hash handler

  The first interpreter iteration writes the error word and two
  execution-data fields. The copy and register saves lie elsewhere.

  Checked claims:
  * The actual locking call supplies both saved frames after OP_DUP and the next read.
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

open VerifySequenceFixture (regs)

/-- The checker's initialized fields do not overlap the optional
stack copy or the verifier's return words. -/
theorem callWord {a : Word}
    (call : Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 s)
    (prior : Eval.Payload.CopiedReads live s.regs (child sp) s.mem t.mem)
    (fit : 0x7d80 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x8000)
    (gap : a.toNat + 8 ≤ 0x7ea9 ∨ 0x7eb0 ≤ a.toNat) :
    readLE t.mem a 8 = readLE s.mem a 8 := by
  obtain ⟨_, _, slot, _, _, _, _, data, err, _⟩ := call
  change s.regs 16 = 0x4000 at err
  change s.regs 15 = 0x7e88 at data
  have low : DisjointRead (child sp + -112) 112 a 8 := by
    apply away
    change 0x75f0 + 112 ≤ _ ∧ _ ∧ (0x75f0 + 112 ≤ _ ∨ _ ≤ 0x75f0)
    omega
  have high : DisjointRead (child sp) 1744 a 8 := by
    apply away
    change 0x7660 + 1744 ≤ _ ∧ _ ∧ (0x7660 + 1744 ≤ _ ∨ _ ≤ 0x7660)
    omega
  have stack : DisjointRead (s.regs 10) 24 a 8 := by
    rw [slot]
    apply away
    change 0x7d68 + 24 ≤ _ ∧ _ ∧ (0x7d68 + 24 ≤ _ ∨ _ ≤ 0x7d68)
    omega
  have flag : DisjointRead 0x7ea9 7 a 8 := away (by
    change 0x7ea9 + 7 ≤ _ ∧ _ ∧ (0x7ea9 + 7 ≤ _ ∨ _ ≤ 0x7ea9)
    omega)
  have status : DisjointRead 0x4000 4 a 8 := away (by
    change 0x4000 + 4 ≤ _ ∧ _ ∧ (0x4000 + 4 ≤ _ ∨ _ ≤ 0x4000)
    omega)
  rw [prior a 8 (kept (by omega)) low high stack, Eval.pending, data, err,
    ite_eq_right (by decide)]
  erw [(flag.storeField 0 1 (by decide)).read_store,
    (flag.storeField 3 4 (by decide)).read_store, status.read_store]

/-- The locking setup and duplication leave the
verifier's P2SH selector at its original value. -/
theorem callSelector
    (call : Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 s)
    (prior : Eval.Payload.CopiedReads live s.regs (child sp) s.mem t.mem) :
    readLE t.mem (sp + 8) 8 = readLE s.mem (sp + 8) 8 := by
  obtain ⟨_, _, slot, _, _, _, _, data, err, _⟩ := call
  change s.regs 16 = 0x4000 at err
  change s.regs 15 = 0x7e88 at data
  rw [prior _ _ (kept (by decide)) (away (by decide)) (away (by decide))
    (by rw [slot]; exact away (by decide)), Eval.pending, data, err, ite_eq_right (by decide)]
  erw [DisjointRead.read_store (away (by decide)), DisjointRead.read_store (away (by decide)),
    DisjointRead.read_store (away (by decide))]

/-- The saved return state and both canaries still belong to
the locking call when dispatch enters the hash handler. -/
theorem callerAtHash {saved : Memory}
    (call : Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 s)
    (outer : Verify.Saved s.mem sp 0xc0ffee regs) (copy : Verify.EmptyCopy s.mem sp)
    (bit : readLE s.mem (sp + 8) 8 = 0)
    (prior : Eval.Payload.CopiedReads live s.regs (child sp) s.mem t.mem)
    (frame : Eval.ExitFrame permissions saved t.mem coreRV64EvalScriptBase (child sp)
      0x6028 0xc0ffee s.regs) : Caller s.regs t.mem := by
  have step := fun (a : Word) => callWord (a := a) call prior
  have same : Verify.Keeps sp 600 720 s.mem t.mem := by
    intro off lo hi
    apply callWord call prior <;> rw [BitVec.toNat_add, show sp.toNat = 0x7d30 from rfl] <;> omega
  refine ⟨⟨s, call, rfl⟩, ⟨saved, frame.saved, frame.kept⟩, outer.after same, ?_,
    frame.check.2.1, frame.check.2.2.2.2.2.1, (callSelector call prior).trans bit⟩
  exact ⟨(step _ (by decide) (by decide)).trans copy.1,
    (step _ (by decide) (by decide)).trans copy.2.1,
    (step _ (by decide) (by decide)).trans copy.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

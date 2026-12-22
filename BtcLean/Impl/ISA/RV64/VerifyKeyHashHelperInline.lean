import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperSave

/-!
  # Inline script storage at RV64 EvalChecksig

  The helper subtracts the script endpoints before choosing external or
  inline storage for the script code.

  Checked claims:
  * The 25-byte script enters the inline copy loop with the correct length.
  * The stored version is zero and the saved registers remain untouched.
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

/-- The interpreter stores the base version separately from the inline script length. -/
def CheckLengths (m : Memory) : Prop :=
  readLE m (checkFrame + 20) 4 = 0 ∧ readLE m (checkFrame + 84) 4 = 25

/-- The inline script copy runs with the source and destination at the same index. -/
def CheckCursor (i : Nat) (r : Nat → Word) : Prop :=
  r 6 = checkFrame + 56 + word i ∧ r 12 = 0x10000 + word i ∧ r 14 = checkFrame + 81

private theorem storedSize (m : Memory) (a : Word) (x : Word) (hx : x = 0 ∨ x = 25) :
    readLE (storeLE 4 m a x) a 4 = x := by
  have off (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rcases hx with rfl | rfl <;> simp (config := { decide := true }) only
    [readLE, storeLE, off, ↓reduceIte]

set_option maxHeartbeats 1600000 in
-- Check the mixed-width initialization of the 32-byte prevector.
/-- A 25-byte locking range fits the inline CScript. The linked helper initializes
its length, saves version zero and enters the byte loop without an allocation. -/
theorem startCheckCopy {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (regs : CheckLive array r bits) (start : r 12 = 0x10000) (stop : r 13 = 0x10000 + 25) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 278, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 350 ∧ CheckLive array u.regs bits ∧
      u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧ CheckCursor 0 u.regs ∧
      CheckLengths u.mem ∧ Framed m u.mem checkFrame 120) := by
  have top := regs.1
  have ver := regs.2.1
  rv_window mapped ex
  rv_stores mapped ex as ready with [top, start, stop, ver]
  rv_window ready ex
  rv_window ready ex
  rv_stores ready ex as current with [top, start]
  rw [stop, start, ite_eq_right (by decide)]
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ⟨rfl, start, rfl⟩, ?_, ?_⟩
  · simpa (config := { decide := true }) only [CheckLive, put_apply, ↓reduceIte] using regs
  · dsimp only
    refine ⟨?_, ?_⟩
    · simp (disch := decide) only [DisjointRead.read_field]
      exact storedSize _ _ 0 (.inl rfl)
    exact storedSize _ _ 25 (.inr rfl)
  · iterate 7
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

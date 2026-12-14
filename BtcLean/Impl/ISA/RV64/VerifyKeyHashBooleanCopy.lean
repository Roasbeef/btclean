import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanInstall

/-!
  # The RV64 short Boolean copy

  Both static result vectors use the short branch. Only the true
  object supplies a readable byte to the instruction at the copy.

  Checked claims:
  * Both paths rejoin after copying exactly the initialized contents.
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

/-- Only a true value writes a byte to a new payload. -/
def copiedBoolean (m : Memory) (bit : Bool) : Memory :=
  if bit then storeLE 1 m (payload 2) 1 else m

/-- The short-copy branch on the actual object size copies one
byte for a match. Both paths rejoin with the same source length,
slot, comparison bit and depth multiplier. -/
theorem copyBoolean {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (dst : r 15 = booleanDestination bit) (src : r 11 = booleanStart bit)
    (one : r 14 = 1) (len : r 26 = booleanLength bit)
    (value : readLE m 0x13000 1 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6390, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 6408 ∧ t.regs 15 = booleanDestination bit ∧
      t.regs 26 = booleanLength bit ∧ t.regs 25 = r 25 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = copiedBoolean m bit) := by
  rv_window mapped ex
  rv_window mapped ex
  rw [len, one]
  cases bit
  · rw [ite_eq_right (by decide)]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, dst, len, rfl, rfl, ⟨fun _ _ => rfl, rfl⟩, rfl⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  change r 11 = 0x13000 at src
  rw [src, value]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as written with [dst]
  refine ⟨_, .refl, rfl, dst, len, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueRequest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanCopy
import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultPublish

/-!
  # Copying the true CHECKSIG byte on RV64

  The static byte is read on the one-byte branch. The caller
  keeps its length, its first slot and the depth multiplier.

  Checked claims:
  * The checked copy installs the linked byte at the allocated address.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [room : StackRoom (BitVec 64)]

/-- The short copy reads one from the linked true vector and writes
that byte to the new allocation before rejoining stack publication. -/
theorem copyTrueResult
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (dst : r 15 = booleanDestination true) (src : r 11 = booleanStart true)
    (one : r 14 = 1) (len : r 26 = booleanLength true) (slot : r 25 = headers room.slots)
    (value : readLE m 0x13000 1 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7562, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7580 ∧ t.regs 15 = booleanDestination true ∧
      t.regs 26 = booleanLength true ∧ t.regs 25 = headers room.slots ∧
      DepthRegs r t.regs ∧ t.mem = copiedBoolean m true) := by
  rv_window mapped ex
  rv_window mapped ex
  rw [len, one, ite_eq_left (by decide)]
  rv_window mapped ex
  change r 11 = 0x13000 at src
  rw [src, value]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as written with [dst]
  refine ⟨_, .refl, rfl, dst, len, slot, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

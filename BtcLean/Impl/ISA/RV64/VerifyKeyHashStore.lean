import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopied

/-!
  # Publishing the new RV64 stack vector

  The return value points into the payload pool. The next
  release uses the separate vector in the local frame.

  Checked claims:
  * The end stores publish a twenty-byte item and extend the stack by one.
  * After deleting the local vector the caller jumps to the stack check.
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

/-- The vector end advances twenty bytes and the stack end
advances one header. -/
def published (m : Memory) : Memory :=
  store64 (store64 m (headers 4 + 56) (payload 2 + 20)) (sp + 64) (headers 4 + 72)

/-- Both end stores precede the sized deletion of the original
twenty-byte source allocation. -/
theorem publishCall
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (dst : r 10 = payload 2)
    (slot : r 8 = headers 4 + 48) (len : r 20 = 20) (src : r 25 = reader 20)
    (write : Span permissions.writable (headers 4) 96)
    (endPtr : readLE m (sp + 64) 8 = headers 4 + 48)
    (cap : readLE m (child sp + 832) 8 = reader 20 + 20) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 1960, r, m⟩ (fun call =>
      call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 1992 ∧
      call.regs 10 = reader 20 ∧ call.regs 11 = 20 ∧
      LoopRegs r call.regs ∧ call.mem = published m) := by
  rv_window mapped ex
  rw [head, dst, len, slot, BitVec.add_assoc (headers 4), show (48 : Word) + 8 = 56 from rfl]
  refine ⟨access (by decide), ?_⟩
  erw [endPtr]
  refine resumeStore ex (Spend.rvSlot write (by decide) (by decide) (by decide) (by decide))
    mapped ?_
  intro first
  rv_window first ex
  rw [head]
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ first ?_
  intro second
  rv_window second ex
  rw [top, src]
  refine ⟨access (by decide), ?_⟩
  have a : DisjointRead (headers 4 + 56) 8 (child sp + 832) 8 := away (by decide)
  have b : DisjointRead (sp + 64) 8 (child sp + 832) 8 := away (by decide)
  erw [b.read_store, a.read_store, cap]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The linked return site jumps straight to the stack check. -/
theorem resumeAfterDelete
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 1992, r, m⟩ (fun next =>
      next.pc = coreRV64EvalScriptBase + 460 ∧ next.regs = r ∧ next.mem = m) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

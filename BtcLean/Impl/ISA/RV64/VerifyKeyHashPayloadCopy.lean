import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadMove
import BtcLean.Impl.ISA.RV64.ForwardCopy

/-!
  # The RV64 signature copy loop

  The source pointer starts at the caller's signature. The destination
  starts just past the header, independent of the storage choice.

  Checked claims:
  * The loop copies the original bytes and preserves the return frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open scoped ForwardCopy

variable {dst : Word}

/-- The linked signature loop returns with a complete copy of the
payload, restoring its loop invariant once per source byte. -/
theorem copyPayload
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : BuilderBase r q) (start : q 15 = ptr) (cursor : q 8 = dst)
    (stop : q 13 = dst + word n) (read : Span permissions.readable ptr n)
    (write : Span permissions.writable dst n) (gap : DisjointRead dst n ptr n)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 160, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 176 ∧ BuilderBase r t.regs ∧
      Core.Copy.Prefix m t.mem ptr dst n n) := by
  obtain ⟨t, run, pc, copied, _, _, keep⟩ := ForwardCopy.run
    (fromReg := 15) (toReg := 8) (tmp := 14) (limit := 13)
    (pc := coreRV64BuildSignatureScriptBase + 160) (done := coreRV64BuildSignatureScriptBase + 176)
    (r := q) mapped ex read write gap pos (by omega) start cursor stop (by decide)
    (by rv_copy_step ex)
  refine ⟨t, run, pc, ⟨(keep 2 (by decide)).trans regs.1, (keep 18 (by decide)).trans regs.2.1,
    (keep 21 (by decide)).trans regs.2.2.1, ?_⟩, copied⟩
  intro j hj
  refine (keep j ?_).trans (regs.2.2.2 j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

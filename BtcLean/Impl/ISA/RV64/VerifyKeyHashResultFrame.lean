import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReturned

/-!
  # The caller frame after the signature result store

  The final write is disjoint from the caller, the vectors and the
  script cursor. Only the one-byte decision lives in the caller frame.

  Checked claims:
  * The helper preserves the loop registers and verification caller.
  * The stack still holds the two original inputs at the return site.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (signatureBuffer)
open Eval.Dup (LoopRegs)

variable {result : Bool}

/-- The fixed and nonvolatile interpreter registers all survive the helper. -/
theorem HelperReturned.loop (h : HelperReturned result t u v) : LoopRegs t.regs v.regs := by
  obtain ⟨_, top, gp, tp, _, head, x18, x19, _, x21, x22, x23, x24, _, _, x27⟩ :=
    h.preserved
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reads outside the nested frames, the two outgoing words, the
Boolean destination and the temporary allocation survive the whole call. -/
theorem HelperReturned.read {a : Word}
    (h : HelperReturned result t u v) (call : AtSigCall hash signature key ptr address array s t)
    (before : HelperReads t.mem u.mem)
    (nested : DisjointRead deleteScratch 576 a n)
    (out : DisjointRead (child sp) 16 a n)
    (dest : DisjointRead (child sp + 202) 1 a n)
    (buf : DisjointRead signatureBuffer 784 a n) :
    readLE v.mem a n = readLE s.mem a n := by
  rw [h.mem, decisionMemory, dest.read_store, before a n nested buf, call.mem]
  exact sigMemory_read _ out dest

/-- The signature helper leaves the entire verification caller intact. -/
theorem HelperReturned.caller (h : HelperReturned result t u v)
    (call : AtSigCall hash signature key ptr address array s t)
    (before : HelperReads t.mem u.mem) : PreservesCaller s.mem v.mem := by
  intro a fit low gap
  apply h.read call before
  all_goals exact callerAway fit low gap (by decide)

/-- Both original operands are still owned by the interpreter when
the helper returns. Only its Boolean output was written on this last leg. -/
theorem HelperReturned.store (h : HelperReturned result t u v)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    Store permissions live v.mem (sp + 56) [(ptr, signature), (address, key)]
      array 4 (reader 20) 20 := by
  have old := memory.store
  rw [h.mem]
  refine ⟨old.pos, old.fits, old.header.after ?_, old.afterReads ?_, old.reader⟩
  · intro i hi
    exact ((show DisjointRead (child sp + 202) 1 (sp + 56) 24 from away (by decide)).field
      i 8 hi).read_store ..
  intro a k _ gap
  exact (gap _ _ (kept (by decide))).read_store ..

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

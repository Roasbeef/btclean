import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPopDelete
import BtcLean.Impl.ISA.X86.VerifyUnlockPopDepth

/-!
  # Restoring the flagged two-item stack after a match

  The sized delete uses the concrete caller response. The saved
  pointer still addresses the original active vector on return.

  Checked claims:
  * The matching result is released before the +12725 depth check.
  * The original signature and key remain in their two active slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.TokenizerImages
open Core.StackItems (Items prior)

variable {hash signature key : List UInt8} {address array a : Word}
  {call entry next back : State} {items : Items}

open Core.StackItems (Items headersOfReads)

/-- The prior signature and key retain their exact contents and
allocations, and the new occupied end excludes the released byte. -/
theorem BooleanTest.main (test : BooleanTest hash signature key array ptr address v u t)
    (h : BooleanRelease signature key array ptr address t back) :
    MainStack permissions live back.mem sp array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨contents, owned, slots⟩ := test.pair
  refine ⟨by simp, by simp, ⟨?_, ?_, ?_⟩,
    contents.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · exact (h.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans test.header.1
  · obtain ⟨_, _, _, deletion, _, _, _, _, mem⟩ := h.via
    rw [mem, deletion.mem, Eval.Equal.afterPop, Scan.read_eight]
    rfl
  · exact (h.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans test.header.2.2
  · intro i k bound
    have small : i + k ≤ 48 := bound
    have fit : i + k ≤ 96 := by omega
    have apart (a n) (area : Span live a n) : DisjointRead a n array 96 :=
      (slots.apart (prior _ area)).flip
    exact h.read ((apart _ _ (held (by decide))).field i k fit)
      ((apart _ _ (held (by decide))).field i k fit)
  intro a k _ gap
  exact h.read (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On equality the reached popstack helper tail-calls the concrete delete
responder, which returns directly to the interpreter after the CALL. -/
theorem BooleanTest.pop
    (h : BooleanTest hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (same : Hash160.hash160 key = hash) :
    ∃ back, BooleanRelease signature key array ptr address t back := by
  obtain ⟨pop, call⟩ := h.invokePop handler size same
  obtain ⟨req, jump⟩ := h.tailCall call same
  obtain ⟨_, _, del, _⟩ := handler.loaded size h.reads
  have ex : UserSpan permissions.executable coreAMD64SizedDeleteBase coreAMD64SizedDelete.size :=
    executable (by decide) (by decide +kernel)
  have abi := VerifyWitness.resume_abi live req 0
  have keep := abi.2.2.2.1
  refine ⟨VerifyWitness.resume req 0, h.fresh,
    ⟨pop, req, call, jump, Eval.preserve (call.trace.trans jump.trace) del ex, ex,
      deleteAt jump.pc, abi, rfl⟩, jump.entry.2.2.2.2.1, (keep 3 (by decide)).trans jump.stack,
    ⟨?_, (keep 5 (by decide)).trans jump.bp, (keep 12 (by decide)).trans jump.script⟩,
    jump.tls, (VerifyWitness.resume_direction ..).1⟩
  rw [abi.2.1, jump.entry.1]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

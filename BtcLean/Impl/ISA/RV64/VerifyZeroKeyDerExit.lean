import BtcLean.Impl.ISA.RV64.VerifyBackupDerExit
import BtcLean.Impl.ISA.RV64.VerifyBothNullFrame
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyEncoding

/-!
  # The interpreter return after SIG_DER with an empty RV64 key

  CHECKSIG fails before it consumes an operand. The signature and the null
  key header are still on the stack when EvalScript returns.

  Checked claims:
  * The helper's writes preserve both callers and the optional saved copy.
  * The interpreter frees its reader and returns zero with SIG_DER.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Verify
open Core.SequencePool (headers reader)
open BtcLean.Script (Flags)
open KeyHash (HelperReads ImageAt releaseReaderFrom)

set_option maxRecDepth 65536

variable {m heap : Memory} {s w z call site failed out : State}
  {hash xs : List UInt8} {flags : Flags}

/-- Both save areas and the optional empty-key copy survive the helper's
frame and its push buffer. -/
theorem ZeroKeyReturnState.helper (caller : ZeroKeyReturnState flags xs s m)
    (size : xs.length ≤ 520) (same : HelperReads m heap) :
    ZeroKeyReturnState flags xs s heap := by
  have inner := helperField (a := child sp) (k := 1744) same (away (by decide)) (away (by decide))
  have outer := helperField (a := sp) (k := 720) same (away (by decide)) (away (by decide))
  apply caller.after size
  · intro off _ hi
    simpa [word] using inner off.toNat 8 hi
  · intro off _ hi
    simpa [word] using outer off.toNat 8 hi
  · exact outer 8 8 (by decide)
  · exact helperField same (away (by decide)) (away (by decide))
  · exact helperField same (away (by decide)) (away (by decide))
  · exact same _ _ (away (by decide)) (away (by decide))
  exact same _ _ (away (by decide)) (away (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- EvalScript has returned zero to VerifyScript with SIG_DER. The two
original stack entries are still present and the key has no payload. -/
def ZeroKeyDerExit (flags : Flags) (hash xs : List UInt8) (s failed out : State) : Prop :=
  (∃ start stop, CheckedTrace permissions failed start ∧
    start.pc = coreRV64EvalScriptBase + 538 ∧
    KeyHash.DeleteAt (reader 20) 20 (coreRV64EvalScriptBase + 606) start stop ∧
    Returns permissions stop (· = out)) ∧
  out.pc = coreRV64VerifyScriptBase + 328 ∧ out.regs 10 = 0 ∧
  ZeroKeyReturnState flags xs s out.mem ∧ GetOp.Restored s.regs out.regs ∧
  ImageAt hash out.mem ∧ (readLE out.mem 0x4000 4).truncate 32 = 23 ∧
  Eval.Payload.Initial.Slots permissions live out.mem (sp + 56)
    [(firstPtr xs, xs), (0, [])] (headers 4) 4 (reader 20) 20

/-- The failed helper leads through the interpreter's reader release to the
original locking call, for either P2SH setting. -/
theorem ZeroKeySigCall.derExit (h : ZeroKeySigCall flags hash xs s w z call)
    (size : hash.length = 20) (bound : xs.length ≤ 520)
    (before : HelperReads call.mem site.mem)
    (bad : KeyHash.Bip66.Rejected flags hash xs [] (firstPtr xs) 0 (headers 4)
      call.regs site failed) :
    ∃ out, ZeroKeyDerExit flags hash xs s failed out := by
  obtain ⟨written, nested, status⟩ := bad.writes
  have held := nestedHelper before nested
  have caller : ZeroKeyReturnState flags xs s failed.mem :=
    status.symm ▸ (h.saved.helper bound held).status bound 23
  have keep : ∀ i n : Nat, i + n ≤ 40 →
      readLE failed.mem (child sp + 312 + word i) n =
        readLE call.mem (child sp + 312 + word i) n := by
    intro i n hi
    have gap : DisjointRead 0x4000 4 (child sp + 312) 40 := away (by decide)
    rw [status, (gap.field i n hi).read_store]
    exact helperField held (away (by decide)) (away (by decide)) i n hi
  obtain ⟨_, _, _, _, _, first, last, _⟩ := h.entry.active.control
  have first := (keep 24 8 (by decide)).trans first
  have last := (keep 32 8 (by decide)).trans last
  obtain ⟨finish, vec⟩ := h.entry.active.vector
  have head := vec.after fun i hi => keep i 8 (by omega)
  obtain ⟨r, _, _, prior, regs⟩ := h.entry.active.caller
  have same : r = s.regs := prior.1
  subst r
  obtain ⟨top, gp, tp, _⟩ := regs.1
  obtain ⟨_, stack, global, thread, _⟩ := bad.restored
  have image := bad.memory.image
  obtain ⟨mapped, ex⟩ := image.interpreter size
  obtain ⟨a, path, loc, spEq, gpEq, tpEq, no, empty, stop, mem⟩ :=
    failedCheckSig mapped ex (stack.trans top) bad.failed first last
  rw [← bad.pc.trans h.entry.args.2.1] at path
  have current := image.trace path
  have now : ZeroKeyReturnState flags xs s a.mem := mem.symm ▸ caller
  rw [← mem] at head
  obtain ⟨last, release, beforeRet, back, run, ret, step, pc, restore, zero, finalMem⟩ :=
    releaseReaderFrom (cap := 20) (by decide) (r := s.regs) (q := registers flags)
      ⟨s, now.call, rfl⟩ now.inner
      now.cell now.key current size loc spEq (gpEq.trans (global.trans gp))
      (tpEq.trans (thread.trans tp)) empty stop head
  have saved := finalMem.trans mem
  exact ⟨back, ⟨a, last, path, loc, release, beforeRet, back, run, ret, step, rfl⟩,
    pc.trans caller.call.2.1, zero.trans no, saved.symm ▸ caller, restore, saved.symm ▸ image,
    saved.symm ▸ bad.status, saved.symm ▸ bad.memory.store.toSlots⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

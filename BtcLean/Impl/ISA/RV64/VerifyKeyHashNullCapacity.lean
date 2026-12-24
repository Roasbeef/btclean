import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullInsert
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInline

/-!
  # The inline RV64 branch for an empty CScript payload

  The inserted OP_0 counts toward the inline capacity. Reloading the
  null vector supplies zero bytes for the payload and the checked branch
  after the suffix move skips the payload copy loop.

  Checked claims:
  * The capacity test keeps the one-byte inline representation.
  * The count update reaches the builder epilogue without a source read.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

/-- The null interval skips the payload loop after storing the one-byte count. -/
theorem countNullPayload
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : PayloadRegs r 0 0 q) (cursor : q 8 = pushObject + 1)
    (old : readLE m (pushObject + 28) 4 = 1) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 138, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 176 ∧ BuilderBase r t.regs ∧
      t.mem = payloadCount m 1) := by
  have obj := regs.1.2.1
  have first := regs.2.1
  have len := regs.2.2.1
  have low := regs.2.2.2.1
  have last := regs.2.2.2.2
  rv_window mapped ex
  rw [obj, old]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as after with [first, len, low, last, cursor]
  simp only [first, last, word, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, beq_self_eq_true,
    ↓reduceIte]
  refine ⟨_, .refl, rfl, ⟨regs.1.1, obj, regs.1.2.2.1, ?_⟩, rfl⟩
  intro j hj
  have same := regs.1.2.2.2 j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Inserting the marker preserves every read outside the helper scratch. -/
theorem NullBuilder.afterInsert (h : NullBuilder hash array t b bits)
    (head : AtHeader (keyHashScript hash) [] array b y y) : Framed t.mem y.mem deleteScratch 576 :=
  fun _ _ gap => (head.reads _ _ (gap.storeField 144 192 (by decide))
    (gap.storeField 424 32 (by decide))).trans (h.scratch _ _ gap)

/-- The measured capacity test identifies a one-byte inline push with
the two original null pointers as its source interval. -/
theorem NullBuilder.capacity (h : NullBuilder hash array t b bits)
    (call : NullSigCall hash key address array s t bits)
    (head : AtHeader (keyHashScript hash) [] array b y y) (size : hash.length = 20) :
    ∃ v, AtCapacity [] 0 b y v := by
  have bound : ([] : List UInt8).length ≤ 520 := by decide
  have width := (headerWidth bound).2
  have loaded := head.image.mapped (keyHashSmall size) (imageIndex coreRV64BuildSignatureScriptBase)
    rfl (by decide +kernel)
  have ex := executable .buildSignature (by decide +kernel)
  obtain ⟨a, start, pc, held, cap, old, untouched⟩ :=
    loadPayload loaded ex head.regs head.inlineBytes.1 (call.header (h.afterInsert head))
      bound width
  erw [← head.pc] at start
  obtain ⟨v, test, branch, regs, cursor, zero, total, initial, mem⟩ :=
    payloadCapacity (start.mapped loaded ex.2) ex held cap old bound width
  rw [← pc] at test
  exact ⟨v, start.trans test, branch, regs, ⟨cursor, zero, total, initial⟩,
    mem.trans untouched⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

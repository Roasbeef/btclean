import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanRelease

/-!
  # The x86-64 status and saved frames after an equality failure

  The interpreter has written the EQUALVERIFY status and pushed
  only the reader release link. Both save areas and the true
  caller link survive these writes.

  Checked claims:
  * Repeating the same error report leaves memory unchanged.
  * The saved frames, external bytes and live operands survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open BtcLean.Impl.Btcd.RiscV (storeLE)

/-- Only the reader link and the caller's status field change. -/
theorem failedRead (m : Memory) (link : DisjointRead (sp - 8) 8 a n)
    (status : DisjointRead (registers 9) 4 a n) :
    readLE (failedMemory m) a n = readLE m a n := by
  rw [failedMemory, link.read_store, status.read_store]

/-- Re-reporting status 11 after reader cleanup is idempotent. -/
theorem alreadyFailed (m : Memory) :
    report (failedMemory m) (registers 9) 11 = failedMemory m := by
  have gap : DisjointRead (sp - 8) 8 (registers 9) 4 :=
    separate (by decide) (by decide) (by decide)
  funext a
  rw [report, ite_eq_right (by decide)]
  by_cases touched : (a - registers 9).toNat < 4
  · have outside := gap _ touched
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at outside
    simp only [failedMemory, storeLE, ite_eq_left touched, ite_eq_right (not_lt.mpr outside)]
  simp only [storeLE, ite_eq_right touched]

/-- The status and link writes leave the caller's two sets of
saved registers and the backup stack in place. -/
theorem Caller.failed (c : Caller m) : Caller (failedMemory m) :=
  c.after fun _ _ _ low _ _ status => failedRead m (low.storeField 4096 8 (by decide)) status

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- External bytes, including the guard and public return address,
are outside both writes. -/
theorem Source.failed (source : Source hash m) : Source hash (failedMemory m) :=
  source.after fun _ _ h => failedRead m (h.2.storeField 4096 8 (by decide))
    (h.1.2.2.2 (by decide))

omit supplied in
/-- The active prefix remains allocated, ordered and unchanged. -/
theorem failedStack (stack : Eval.Payload.Appended permissions live m array 4 items)
    (fits : items.length ≤ 4) :
    Eval.Payload.Appended permissions live (failedMemory m) array 4 items := by
  obtain ⟨contents, owned, slots⟩ := stack
  have keep (a : Word) (n : Nat) (away : ∀ b k, Span live b k → DisjointRead b k a n) :
      readLE (failedMemory m) a n = readLE m a n :=
    failedRead m (away _ _ (held (by decide))) (away _ _ (held (by decide)))
  refine ⟨contents.after (Core.StackItems.headersOfReads ?_)
    (owned.protectedReads (fun _ _ _ => keep _ _)), owned, slots⟩
  intro i n bound
  exact keep _ _ fun _ _ span => (slots.apart (prior items span)).flip.field i n (by omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

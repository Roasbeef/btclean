import BtcLean.Impl.ISA.X86.VerifyUnlockFlagFirst

/-!
  # Regions protected by a single P2SH backup iteration

  The only caller word written inside the loop is the common
  return address. One destination header and the active payload
  allocation lie outside the original stack's live storage.

  Checked claims:
  * Both possible destination headers are writable and separate from the source.
  * An iteration preserves all earlier allocations and the other header.
  * Completing the second item preserves the first copied item's bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

variable {second : Bool} {m out heap : Memory} {a : Word} {n : Nat}

/-- The caller, code and script regions precede the three reserved allocations. -/
theorem initial (h : Span live a n) : Span (occupied vector) a n :=
  h.mono fun _ x => .inl (lt_trans (lower _ x) (by decide))

/-- The new array is reserved before either payload buffer. -/
theorem earlier (second : Bool) (h : Span (occupied vector) a n) :
    Span (occupied (buffer second)) a n :=
  h.mono fun _ x => x.imp_left fun lt => lt_of_lt_of_le lt (by cases second <;> decide)

/-- Both source slots are readable in the active array. -/
theorem sourceRead (second : Bool) : UserSpan permissions.readable (source second) 24 :=
  readable (by cases second <;> decide)

/-- Both destination slots are writable in the reserved array. -/
theorem cursorWrite (second : Bool) : UserSpan permissions.writable (cursor second) 24 := by
  cases second
  · exact vectorFresh.2.1.field 0 24 (by decide)
  exact vectorFresh.2.1.field 24 24 (by decide)

/-- The source vector and current destination are separate. -/
theorem cursorAway (second : Bool) (h : Span (occupied vector) a n) :
    DisjointRead (cursor second) 24 a n := by
  cases second
  · exact (vectorFresh.apart h).storeField 0 24 (by decide)
  exact (vectorFresh.apart h).storeField 24 24 (by decide)

/-- Each payload allocation protects the corresponding vector header. -/
theorem headerLive (second slot : Bool) :
    Span (occupied (buffer second)) (cursor slot) 24 := by
  have whole : Span (occupied (buffer second)) vector 48 :=
    (Core.StackItems.regionSpan (fun _ => False) (addr := vector) (n := 48)
      (by decide)).mono fun _ h => h.elim False.elim (afterVector second)
  cases slot
  · exact whole.field 0 24 (by decide)
  exact whole.field 24 24 (by decide)

/-- One loop iteration may change its own header, the current
allocation and the verifier's single CALL slot. -/
def Kept (second : Bool) (m out : Memory) : Prop :=
  ∀ a n, Span (occupied (buffer second)) a n →
    DisjointRead (sp + 1864#64) 8 a n → DisjointRead (cursor second) 24 a n →
    readLE out a n = readLE m a n

/-- Consecutive operations within the same iteration preserve the same reads. -/
theorem Kept.trans (left : Kept second m heap) (right : Kept second heap out) :
    Kept second m out :=
  fun _ _ span link dst => (right _ _ span link dst).trans (left _ _ span link dst)

/-- The original stack and caller remain intact outside the common return word. -/
theorem Kept.prior (h : Kept second m out) :
    Heap.Preserved (occupied vector) (sp + 1864#64) 8 m out :=
  fun _ _ span link => h _ _ (earlier second span) link (cursorAway second span)

/-- The second iteration cannot overwrite a completed first slot
or any byte in the earlier payload. -/
theorem Kept.first {bytes : List UInt8} (h : Kept true m out)
    (small : bytes.length ≤ 520)
    (item : Output.Holds m (cursor false) (buffer false)
      (buffer false + word bytes.length) bytes) :
    Output.Holds out (cursor false) (buffer false) (buffer false + word bytes.length) bytes := by
  have header : Span (occupied (buffer true)) (cursor false) 24 :=
    headerLive true false
  refine ⟨item.1.after ?_, ?_⟩
  · intro i hi
    exact h _ _ (header.field i 8 hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (sp + 1864#64) 8 (cursor false) 24).field i 8 hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (cursor true) 24 (cursor false) 24).field i 8 hi)
  intro i hi
  have bytesSpan : Span (occupied (buffer true)) (buffer false) bytes.length :=
    (Core.StackItems.regionSpan (fun _ => False) (addr := buffer false) (n := bytes.length)
      (bufferFresh false small).2.1.1).mono fun _ x => x.elim False.elim (afterFirst small)
  have gap : DisjointRead (sp + 1864#64) 8 (buffer false) bytes.length :=
    ((bufferFresh false small).apart (earlier false (initial (held (by decide))))).flip
  have self : DisjointRead (cursor true) 24 (buffer false) bytes.length :=
    ((bufferFresh false small).apart (headerLive false true)).flip
  have eq := h _ _ (bytesSpan.field i 1 hi) (gap.field i 1 hi) (self.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (item.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

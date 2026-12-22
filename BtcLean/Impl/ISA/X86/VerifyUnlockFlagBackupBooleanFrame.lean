import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanPlace

/-!
  # Protected reads at the flagged EQUALVERIFY test

  The newly published third item can reuse the retired digest's
  storage. Neither it nor the third slot overlaps the P2SH backup.

  Checked claims:
  * The linked path preserves the caller fields and saved stack.
  * The original interpreter fields and external reads survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {b t u v : State} {ptr : Word} {n : Nat}

open Core.StackItems (Items)
open StackCopy (DataAllocation)

variable {hash signature key : List UInt8} {address array fresh a : Word} {out w alloc : State}
  {items : Items}

private theorem safeByte (old : ReleasedOperands hash signature key ptr address array fresh v out u)
    (span : Span (releaseLive array [(ptr, signature), (address, key)]) a n) :
    DisjointRead (Core.SequencePool.payload 2) 1 a n := by
  simpa only [old.slot, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    (old.digest.apart span).storeField 0 1 (by decide)

/-- Save areas, headers and earlier payloads survive the writes
to the free slot, optional payload, end field and return link. -/
theorem BooleanStep.keep (h : BooleanStep hash key array u w alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u)
    (span : Span (releaseLive array [(ptr, signature), (address, key)]) a n)
    (link : DisjointRead (sp - 8) 8 a n) (slot : DisjointRead (array + 48) 24 a n)
    (main : DisjointRead (sp + 1992#64) 8 a n) :
    readLE t.mem a n = readLE u.mem a n := by
  rw [h.mem, placedReads _ _ _ slot (safeByte old span) main, h.ready.frame _ _ link slot,
    h.select.mem]

private theorem protect (area : Span live a n) (array : Word) (items : Items) :
    Span (releaseLive array items) a n :=
  area.mono fun _ h => .inl (.inl (.inl h))
/-- Boolean publication preserves the complete locking caller and
the reserved P2SH region, including when the freed byte is reused. -/
theorem BooleanStep.preserves (h : BooleanStep hash key array u w alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u)
    (slots : array = Core.SequencePool.headers 4) : LiteralKeeps u.mem t.mem := by
  subst array
  have heap : DataAllocation reserved permissions (Core.SequencePool.headers 4) 96 :=
    StackItems.extendFresh (StackItems.restrictFresh old.stack.storage.2.2
      (fun _ hx => .inl hx)) (separate (by decide) (by decide) (by decide))
  have byte : DataAllocation reserved permissions (Core.SequencePool.payload 2) 20 := by
    rw [← old.slot]
    apply StackItems.extendFresh
    · exact StackItems.restrictFresh old.digest fun _ hx => .inl (.inl (.inl hx))
    rw [old.slot]
    exact separate (by decide) (by decide) (by decide)
  intro b k gap
  have slot := (heap.apart gap.1).storeField 48 24 (by decide)
  have safe : DisjointRead (Core.SequencePool.payload 2) 1 b k := by
    simpa using (byte.apart gap.1).storeField 0 1 (by decide)
  rw [h.mem, placedReads _ _ _ slot safe (gap.2.2.2.2.1.storeField 8 8 (by decide)),
    h.ready.frame _ _ (gap.2.1.storeField 4096 8 (by decide)) slot, h.select.mem]

/-- The compared frame and protected external bytes are unchanged
through the branch, optional allocation and result installation. -/
theorem BooleanStep.reads (h : BooleanStep hash key array u w alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u) :
    ComparedReads v.mem t.mem := by
  have keep {a n} (area : Span live a n) (lo : DisjointRead (sp - 8) 8 a n)
      (hi : DisjointRead (sp + 1992#64) 8 a n) :
      readLE t.mem a n = readLE u.mem a n :=
    h.keep old (protect area _ _) lo ((old.stack.apart area).field 48 24 (by decide)).flip hi
  refine ⟨fun _ _ safe => (keep safe.1.1 (safe.2.storeField 4096 8 (by decide))
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (old.reads.1 _ _ safe), ?_⟩
  intro off k fit
  have lo : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have hi : DisjointRead (sp + 1992#64) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have here : Span live sp 1856 := held (by decide)
  refine Eq.trans ?_ (old.reads.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    keep (here.field off.toNat k fit) (lo.field off.toNat k fit) (hi.field off.toNat k fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

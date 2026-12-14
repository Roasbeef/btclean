import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanPlaced

/-!
  # Frames for x86-64 EQUALVERIFY publication

  The selection and optional allocation touch the link and third
  slot. Publication can additionally overwrite the first retired
  digest byte and the stack end, outside both save areas.

  Checked claims:
  * The actual interpreter, caller and external reads agree with
    their values before publication.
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

variable {t : State}

private theorem safeByte (old : ReleasedOperands hash signature key ptr address array fresh v out u)
    (span : Span (releaseLive array [(ptr, signature), (address, key)]) a n) :
    DisjointRead (payload 2) 1 a n := by
  simpa only [old.slot, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
    (old.digest.apart span).storeField 0 1 (by decide)

/-- Save areas, headers and earlier payloads survive the writes
to the free slot, optional payload, end field and return link. -/
theorem BooleanPlaced.keep (h : BooleanPlaced hash signature key array ptr address u alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u)
    (span : Span (releaseLive array [(ptr, signature), (address, key)]) a n)
    (link : DisjointRead (sp - 8) 8 a n) (slot : DisjointRead (array + 48) 24 a n)
    (main : DisjointRead (sp + 1992#64) 8 a n) :
    readLE t.mem a n = readLE u.mem a n := by
  rw [h.mem, placedReads _ _ _ slot (safeByte old span) main, h.start.frame _ _ link slot]

private theorem protect (area : Span live a n) (array : Word) (items : Items) :
    Span (releaseLive array items) a n :=
  area.mono fun _ h => .inl (.inl (.inl h))

/-- Both callee-save areas, including the +523 interpreter return
link, survive the final slot stores. -/
theorem BooleanPlaced.caller (h : BooleanPlaced hash signature key array ptr address u alloc t)
    (old : ReleasedOperands hash signature key ptr address array fresh v out u) :
    Caller t.mem := by
  apply h.start.caller.after
  intro a n area _ _ main _
  rw [h.mem]
  exact placedReads _ _ _ ((old.stack.apart area).field 48 24 (by decide)).flip
    (safeByte old (protect area _ _)) (main.storeField 8 8 (by decide))

/-- The compared frame and protected external bytes are unchanged
through the branch, optional allocation and result installation. -/
theorem BooleanPlaced.reads (h : BooleanPlaced hash signature key array ptr address u alloc t)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

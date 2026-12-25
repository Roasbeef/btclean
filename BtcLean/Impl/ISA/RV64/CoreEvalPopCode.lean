import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalDrop
import BtcLean.Impl.ISA.RV64.CoreEvalTests
import BtcLean.Impl.ISA.RV64.CoreGuard

/-!
  # The code of popstack on RV64

  EQUALVERIFY and CHECKSIGVERIFY remove their answer with a call to the
  function popstack.

  Checked claims:
  * `popBody`: the end of the stack moves back by one header. A nonempty
    element goes to operator delete, which returns to the caller of
    popstack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open X86 (StackReads.beyond StackReads.foreign StackReads.foreignTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : EvalCall}
  {out q back guard cell b : Word} {c : Nat}

/-- The linked entry of popstack. -/
abbrev popEntry : Word := coreRV64PopStackBase

/-- The slots that popstack uses. -/
def popSlots : List (Word × Nat) := [(18446744073709551568#64, 48)]

/-- The stores of popstack. -/
private theorem popChanges {a b c d : Word} :
    Changes (dropRanges E popSlots) m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
      (E.sp + 18446744073709551608#64) a) (E.sp + 18446744073709551600#64) b)
      (E.sp + 18446744073709551592#64) c) (E.sp + 18446744073709551576#64) d) (E.vec + 8#64) q) :=
        by
  have slot (o v : Word) (h : Memory) (i : Nat) (fit : i + 8 ≤ 48)
      (at_ : E.sp + o = E.sp + 18446744073709551568#64 + BitVec.ofNat 64 i) :
      Changes (dropRanges E popSlots) h (storeLE 8 h (E.sp + o) v) :=
    .store (off := i) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) fit at_ _ _
  have sum (o : Word) : E.sp + 18446744073709551568#64 + o =
      E.sp + (18446744073709551568#64 + o) := BitVec.add_assoc _ _ _
  exact ((((slot _ a _ 40 (by decide) (sum _).symm).trans
    (slot _ b _ 32 (by decide) (sum _).symm)).trans
    (slot _ c _ 24 (by decide) (sum _).symm)).trans
    (slot _ d _ 8 (by decide) (sum _).symm)).trans
    (.store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _)

/-- The function popstack. The top header is at `q`. -/
theorem popBody (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (r2 : r 2 = E.sp)
    (r10 : r 10 = E.vec) (link : r 1 = back) (evenBack : back.toNat % 2 = 0)
    (seen : GuardSeen p m (E.sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (read : Span p.readable E.vec 24) (write : Span p.writable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (apart : Apart E.range (E.vec, 24))
    (gap : Apart (E.vec, 24) (cell, 8))
    (source : Span p.readable q 24) (headEven : q.toNat % 8 = 0) (away : Apart E.range (q, 24))
    (vecAway : Apart (E.vec, 24) (q, 24)) (differ : (out == q + 24#64) = false)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = q + 24#64)
    (begin_ : readLE m q 8 = b) (stop : readLE m (q + 16#64) 8 = b + word c) :
    CheckedArrives p ⟨popEntry + 0, r, m⟩ fun t => Changes (dropRanges E popSlots) m t.mem ∧
      readLE t.mem (E.vec + 8#64) 8 = q ∧ (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if b = 0 then t.pc = back
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = back ∧ t.regs 10 = b ∧
        t.regs 11 = word c := by
  have ex := (linked .pop).2
  replace linked := (linked .pop).1
  simp only [Code.base, Code.image] at linked ex
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have x8 := field_access write even 8#64 8 (by decide) (by decide)
  have q0 := first_access source headEven 8 (by decide) (by decide)
  have q16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s1 := seen.slotRead
  have s2 := seen.read
  have at_ : coreRV64PopStackBase + 7065048#64 = guardSlot := by decide
  have low : DisjointRead E.vec 24 (E.sp - BitVec.ofNat 64 65776) 67520 := apart.symm.reads
  have far : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 24 := apart.reads
  have farTop : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 q 24 := away.reads
  have f8 := far.field 8 8 (by decide)
  have f0 : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 E.vec 8 :=
    fun i lt => far i (by omega)
  rv_steps 6 linked ex room [r2, r10, link, at_, seen.slot, seen.value, first, last,
    StackReads.foreign seen.gap, StackReads.foreign seen.slotGap, StackReads.foreign f8,
    StackReads.foreignTop f0, differ]
  have g0 : DisjointRead (E.sp - BitVec.ofNat 64 65776) 67520 q 8 :=
    fun i lt => farTop i (by omega)
  have g16 := farTop.field 16 8 (by decide)
  have h16 (h : Memory) (v : Word) :
      readLE (storeLE 8 h (E.vec + 8#64) v) (q + 16#64) 8 = readLE h (q + 16#64) 8 :=
    vecAway.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  have hcell (h : Memory) (v : Word) :
      readLE (storeLE 8 h (E.vec + 8#64) v) cell 8 = readLE h cell 8 :=
    (gap.mono (vecEnd E)).reads.read_store h v
  rv_norm [StackReads.foreignTop g0, StackReads.foreign g0, begin_]
  by_cases none : b = 0#64
  · rv_steps 3 linked ex room [none, beq_self_eq_true, seen.value, bne, BitVec.xor_self,
      StackReads.foreign seen.gap, StackReads.beyond low, hcell]
    refine ⟨_, .refl, popChanges, X86.StackReads.eight _ _ _,
      by simp [saved, put_apply, r2], ?_⟩
    exact even_link evenBack
  · have some : (b == 0#64) = false := by simpa using none
    rv_steps 3 linked ex room [some, beq_self_eq_true, seen.value, bne, BitVec.xor_self,
      StackReads.foreign seen.gap, StackReads.beyond low, hcell, h16, StackReads.foreign g16,
      stop, X86.Counts.distance]
    refine ⟨_, .refl, popChanges, X86.StackReads.eight _ _ _,
      by simp [saved, put_apply, r2], ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval

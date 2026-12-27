import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.TxNull

/-!
  # The end of CheckTransaction in Core on RV64

  Checked claims:
  * `txDrop`: the function deletes the set and returns.
  * `RejectedState.after`: the deletion leaves the rejection in the state alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m0 m heap : Memory}
  {r u : Nat → Word} {cell v : Word} {tx : Tx} {post : State → Prop} {t : Shape}
  {key : Word → OutPoint} {c : Nat} {gone S R : List (Word × Nat)}

/-- A string survives a step that returns blocks from the time before the string. -/
theorem StringAt.after {a : Word} {n : Nat} {bs : List (Word × Nat)} (h : StringAt p H a n bs m)
    (step : Since H gone S c m heap) (own : H.Owned m a 32)
    (gap : ∀ q ∈ gone ++ S, Apart q (a, 32)) (new : ∀ q ∈ bs, Unused H m0 q)
    (old : ∀ q ∈ gone, 0 < q.2 ∧ H.Owned m0 q.1 q.2) : StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  have copy : Copy m heap a a 32 := fun _ lt =>
    step.keeps.byte own (fun q mem => (gap q mem).reads) lt
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, eq, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · refine .inr ⟨cap, eq, fit, small, by rv_fact, nonzero, mine,
      step.blocks d _ (by omega) nonzero live fun b mem same => ?_, off⟩
    obtain ⟨pos, own⟩ := old b mem
    have first := own 0 pos
    rw [BitVec.add_zero, ← same] at first
    refine new (d, cap + 1) (by simp [eq]) d ?_ first
    rw [Hits, BitVec.sub_self]
    exact Nat.succ_pos _

/-- The rejection survives a step that returns blocks from the time before it. -/
theorem RejectedState.after {st code : Word} (h : RejectedState p H st code m0 m)
    (step : Since H gone S c m heap) (own : H.Owned m st 72)
    (gap : ∀ q ∈ gone ++ S, Apart q (st, 72))
    (old : ∀ q ∈ gone, 0 < q.2 ∧ H.Owned m0 q.1 q.2) : RejectedState p H st code m0 heap := by
  obtain ⟨mode, result, n, k, bs, cs, one, two, newOne, newTwo, apart⟩ := h
  have copy : Copy m heap st st 72 := fun _ lt =>
    step.keeps.byte own (fun q mem => (gap q mem).reads) lt
  refine ⟨by rv_fact, by rv_fact, n, k, bs, cs, ?_, ?_, newOne, newTwo, apart⟩
  · exact one.after step (own.field 8 32 (by decide))
      (fun q mem => (gap q mem).mono_right (part_slice (o := 8) (by decide))) newOne old
  · exact two.after step (own.field 40 32 (by decide))
      (fun q mem => (gap q mem).mono_right (part_slice (o := 40) (by decide))) newTwo old

/-- The strings of the state are still short afterwards. -/
theorem ShortState.after {st : Word} (h : ShortState st m) (step : Since H gone S c m heap)
    (own : H.Owned m st 72) (gap : ∀ q ∈ gone ++ S, Apart q (st, 72)) : ShortState st heap := by
  obtain ⟨one, two⟩ := h
  have copy : Copy m heap st st 72 := fun _ lt =>
    step.keeps.byte own (fun q mem => (gap q mem).reads) lt
  unfold ShortState
  rw [show readLE heap (st + 16#64) 8 = readLE m (st + 16#64) 8 by rv_fact,
    show readLE heap (st + 48#64) 8 = readLE m (st + 48#64) 8 by rv_fact]
  exact ⟨one, two⟩

set_option maxRecDepth 65536 in
/-- The deletion of the set and the return. -/
theorem txDrop (heaps : lib.Covers (heapLibrary H)) (site : TxSite p H tx r m)
    (saved : TxSaved p lib cell r heap) (regs : TxRegs cell r u) (u20 : u 20 = v)
    (set : SetAt p H (r 2 - 224#64) t key m heap) (before : Since H [] R c m heap)
    (small : t.list.length + 1 < 2 ^ 18)
    (next : ∀ q fin, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Since H (nodes t.list) [(r 2 - 4816#64, 4544)] 0 heap fin →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, fin⟩ post) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 944#64, u, heap⟩ post := by
  obtain ⟨link, stack, stackTaken, _, _, _, _, _, _, _⟩ := site
  have code := saved.code
  have host := saved.host
  have code' := code .checkTransaction
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have regs' := regs
  obtain ⟨u2, u18, u19, kept⟩ := regs'
  have root : ∃ x, readLE heap (r 2 - 224#64 + 8#64) 8 = x := ⟨_, rfl⟩
  obtain ⟨x, root⟩ := root
  have root' : readLE heap (r 2 - 216#64) 8 = x := by rv_fact
  have low : r 2 - 272#64 - 4544#64 = r 2 - 4816#64 := by
    rw [BitVec.sub_sub]
    rfl
  have call (w : Nat → Word) (w1 : w 1 = 6561686#64) (w2 : w 2 = r 2 - 272#64) (w10 : w 10 = x) :
      Leads p lib ⟨coreRV64SetEraseBase, w, heap⟩ (Handed H ⟨coreRV64SetEraseBase, w, heap⟩
        (nodes t.list ++ [(r 2 - 4816#64, 4544)]) fun _ fin =>
          Since H (nodes t.list) [(r 2 - 4816#64, 4544)] 0 heap fin) := by
    have := leads_setErase (r := w) host code heaps (by rw [w1]; decide) set before
      (w10.trans root.symm) (by rw [w2, low]; region)
      (by rw [w2, low]; exact taken_part stackTaken (by region)) small
    rwa [w2, low] at this
  rv_run code' 574
  rv_heap (fun one two ten => call _ one two ten) with q out same keeps step
  have off : Apart (r 2 - 4816#64, 4544) (r 2 - 88#64, 88) := by region
  have frame : Copy heap out (r 2 - 88#64) (r 2 - 88#64) 88 := fun _ lt =>
    step.keeps.byte (before.owned (taken_part stackTaken (by region))) (fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
        exact (set.gap (taken_part stackTaken (by region)) inside).symm.reads
      · rw [List.mem_singleton.mp mem]
        exact off.reads) lt
  rv_run code' 574
  refine txExit stack (saved.copied host code frame (fixed_copy same guardFixed)) ?_ (by rv_fact)
    fun q q10 q2 all => next q _ q10 q2 all step
  constructor
  case kept => rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain

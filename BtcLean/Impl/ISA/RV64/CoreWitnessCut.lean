import BtcLean.Impl.ISA.HeapStored
import BtcLean.Impl.ISA.RV64.CoreScriptHashPop
import BtcLean.Impl.ISA.RV64.CoreStackResize

/-!
  # VerifyScript keeps one element after a witness program on RV64

  After a witness program has succeeded, VerifyScript cuts its script stack
  to one element. The block of the last element goes back.

  Checked claims:
  * The stack has lost its last element and the copy of the stack is as
    before.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' back : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows init : List StackRow}
  {row : StackRow} {vals : List (Word × Nat × Word)} {g : Nat → Word} {u : State}
  {post : State → Prop}

/-- The slots that the resize changes. -/
def cutSlots : List (Word × Nat) := [(18446744073709547424#64, 4192)]

/-- A function has cut the stack to its first elements. -/
theorem VerifyStage.cut
    (h : VerifyStage H S base start R mine k m vals out cap (init ++ [row]) out' cap' rows temp)
    (fixed : VerifyFixed p H lib S base start R)
    (gap : ∀ o ∈ (64#64, 8) :: cutSlots, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (fit : ∀ o ∈ cellSlots vals, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
    (trail : HeapTrail H ((R.sp + 64#64, 8) :: (row.blocks ++ spots R.sp cutSlots)) m heap [])
    (last : readLE heap (R.sp + 64#64) 8 = out + word (24 * init.length))
    (work : HeapWork H S base heap (verifyBlocks out cap init out' cap' rows temp ++ mine) k) :
    VerifyStage H S base start R mine k heap vals out cap init out' cap' rows temp := by
  have slot : Part (R.sp + 64#64, 8) S := fixed.slot 64#64 8 (by decide)
  have h1 := h.drop fixed (gap _ List.mem_cons_self)
  have keep := keepsAfter trail.keeps last (h.work.owned ⟨S, List.mem_cons_self, slot⟩)
    (work.owned ⟨S, List.mem_cons_self, slot⟩)
  have inside : ∀ r ∈ spots R.sp cutSlots, Part r S := fun r mem =>
    (R.slots (by decide) r mem).trans fixed.frame.inside
  have low : ∀ o ∈ cutSlots, ∀ z ∈ vectorSlots, SlotsApart o z := by decide
  have own (b : Word × Nat) (mem : b ∈ row.blocks) :
      b ∈ verifyBlocks out cap init out' cap' rows (row.blocks ++ temp) :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem))
  have pairs := h1.work.apart
  simp only [verifyBlocks, ← List.append_assoc] at pairs
  simp only [List.append_assoc] at pairs
  rw [← List.append_assoc] at pairs
  have others := (List.pairwise_append.mp pairs).2.2
  refine h1.after fixed keep ?_ ?_ ?_ work ?_
  · intro r mem z mem'
    rcases List.mem_append.mp mem with mem | mem
    · refine (h1.away ?_ r (own r mem)).symm
      exact (R.slots (os := vectorSlots) (by decide) z mem').trans fixed.frame.inside
    · exact spots_apart low r mem z mem'
  · intro r mem b mem'
    rcases List.mem_append.mp mem with mem | mem
    · exact (others b mem' r (List.mem_append_left _ mem)).symm
    · refine h1.away (inside r mem) b ?_
      rw [verifyBlocks, ← List.append_assoc]
      exact List.mem_append_left _ mem'
  · exact h1.state.kept fixed keep (fun r mem => ⟨r, own r mem, .refl⟩)
      (fun o mem => gap o (List.mem_cons_of_mem _ mem)) fit
  · obtain ⟨names, old, listed⟩ := h.trail
    have small (b : Word × Nat) (mem : b ∈ verifyBlocks out cap init out' cap' rows temp) :
        b ∈ verifyBlocks out cap (init ++ [row]) out' cap' rows temp := by
      simp only [verifyBlocks, stackBlocks, rowBlocks_snoc, List.mem_append] at mem ⊢
      tauto
    refine ⟨names, old.trans trail fun q mem => ?_, fun b mem => listed b (small b mem)⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨R.range, List.mem_append_left _ (by simp [VerifyCall.ranges]),
        R.slot 64#64 8 (by decide)⟩
    rcases List.mem_append.mp mem with mem | mem
    · refine ⟨q, List.mem_append_right _ (listed q ?_), .refl⟩
      simp only [verifyBlocks, stackBlocks, rowBlocks_snoc, List.mem_append]
      tauto
    · exact ⟨R.range, List.mem_append_left _ (by simp [VerifyCall.ranges]),
        R.slots (by decide) q mem⟩

/-- The variables are apart from everything that the resize changes. -/
def Below (vals : List (Word × Nat × Word)) : Prop :=
  Above vals ∧ (∀ o ∈ (64#64, 8) :: cutSlots, ∀ z ∈ cellSlots vals, SlotsApart o z)

/-- The last element of a stack of at most 4,000,001 elements is removed. -/
theorem cutStack (fixed : VerifyFixed p H lib S base start R) (code : CoreWitness.Linked p base)
    (h : VerifyStage H S base start R mine k u.mem vals out cap (init ++ [row]) out' cap' rows temp)
    (below : Below vals) (short : init.length ≤ 4000000) (pc : u.pc = CoreWitness.resizeEntry)
    (link : u.regs 1 = back) (top : u.regs 2 = R.sp) (even : back.toNat % 2 = 0)
    (stack : u.regs 10 = R.sp + 56#64) (size : u.regs 11 = word init.length)
    (next : ∀ v, CallSite R.sp u.regs back v →
      VerifyStage H S base start R mine k v.mem vals out cap init out' cap' rows temp →
      Served p lib post v) : Served p lib post u := by
  have at_ : init.length < (init ++ [row]).length := by simp
  obtain ⟨read, -, -⟩ := h.element fixed at_
  have elem := h.stack.rows init.length at_
  simp only [List.getElem_concat_length] at elem
  obtain ⟨b0, b1, -⟩ := h.stackBounds
  have few := h.stack.fits.trans h.stack.small
  rw [List.length_append, List.length_singleton] at few b1
  have full : R.sp = R.sp + 18446744073709551520#64 + 96#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have low : R.sp + 18446744073709551520#64 - BitVec.ofNat 64 4096 =
      R.sp + 18446744073709547424#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551520#64) (taken := 96)
    (low := 4096) full (by decide) (by decide) (by decide)
  have inside : Part (R.sp + 18446744073709547424#64, 4192) S :=
    fixed.slot 18446744073709547424#64 4192 (by decide)
  have order : (verifyBlocks out cap (init ++ [row]) out' cap' rows temp).Perm
      (row.blocks ++ verifyBlocks out cap init out' cap' rows temp) := by
    simp only [verifyBlocks, stackBlocks, rowBlocks_snoc, List.append_assoc]
    exact (List.Perm.append_left _ (List.perm_append_comm_assoc ..)).trans
      (List.perm_append_comm_assoc ..)
  have apartRow : Apart (R.sp + 18446744073709547424#64, 4192)
      (out + word (24 * init.length), 24) := by
    obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le at_ h.stack.fits)
    exact (h.away inside b (List.mem_append_left _ (List.mem_append_left _ mem))).mono_right part
  have aligned : (out + word (24 * init.length)).toNat % 8 = 0 := by
    have := h.even
    rw [BitVec.toNat_add, X86.Counts.value (by omega)]
    omega
  refine CoreWitness.resizeLast (sp := R.sp + 18446744073709551520#64) (vec := R.sp + 56#64)
    (row := row) (n := init.length) (out := out) (g := u.regs) (back := back)
    (mine := verifyBlocks out cap init out' cap' rows temp ++ mine) (k := k) fixed.ses frame code
    fixed.third (fixed.slot 56#64 16 (by decide))
    ((fixed.frame.room fixed.ses).even 56#64 8 (by decide)) (by
      rw [low]
      exact (show SlotsApart (18446744073709547424#64, 4192) (56#64, 16) by decide).spots)
    { pc := pc
      top := top.trans full
      saved := fun _ _ => rfl
      link := link
      even := even
      stackArg := stack
      sizeArg := size
      small := short
      first := b0
      last := by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using b1
      elem := elem
      read := read
      aligned := aligned
      away := by
        rw [low]
        exact apartRow
      work := by
        rw [← List.append_assoc]
        exact h.work.perm (order.append_right mine) } fun v site work trail last => ?_
  have at64 : R.sp + 56#64 + 8#64 = R.sp + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [at64] at last
  refine next v (full ▸ site) (h.cut fixed below.2 (fun o mem => (below.1 o mem).2)
    (trail.parts fun q mem => ?_) last work)
  simp only [CoreWitness.resizeRanges, low, at64, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), .refl⟩
  · exact ⟨_, List.mem_cons_self, .refl⟩
  · exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash

import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreChecker

/-!
  # The signature copy of the RV64 ECDSA checker

  Checked claims:
  * An empty signature gives the answer zero.
  * Any other signature is in a new block of its own size.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell sp back guard vecSig ptr checker version script : Word}
  {mine : List (Word × Nat)} {k : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {key sig : List UInt8}

/-- The vector with the complete copy. -/
structure Filled (sp a : Word) (body : List UInt8) (last : UInt8) (v : State) : Prop where
  /-- The block is not null. -/
  some : a ≠ 0
  /-- The start in S1. -/
  start : v.regs 9 = a
  /-- The end in S7. -/
  end_ : v.regs 23 = a + word (body.length + 1)
  /-- The start in the vector. -/
  first : readLE v.mem (sp + 8#64) 8 = a
  /-- The end of the block. -/
  stop : readLE v.mem (sp + 24#64) 8 = a + word (body.length + 1)
  /-- The contents. -/
  bytes : ShaReply.argument v.mem a (word (body.length + 1)) = body ++ [last]

/-- The signature is copied. -/
theorem copySig (ses : Session p H lib S base cell) (frame : StackFrame S 61440 224 sp)
    (h : CheckMemory H S base start mine [] (k + 1) g sp guard back key u.mem)
    (small : key.length ≤ 65) (vec : Operand p H S base vecSig ptr sig)
    (limit : sig.length ≤ 520)
    (pc : u.pc = checkRule + 192) (hold : CheckHold g sp checker version script cell u.regs)
    (nine : u.regs 9 = vecSig)
    (none : sig = [] → ∀ v, v.pc = checkRule + 108 → v.regs 8 = 0 → v.regs 2 = sp →
      v.regs 20 = cell → (∀ j ∈ [3, 4, 24, 25, 26, 27], v.regs j = g j) →
      CheckMemory H S base start mine [] (k + 1) g sp guard back key v.mem → Served p lib post v)
    (next : ∀ body last a, sig = body ++ [last] → ∀ v, v.pc = checkRule + 260 →
      CheckHold g sp checker version script cell v.regs → Filled sp a body last v →
      CheckMemory H S base start mine [(a, body.length + 1)] k g sp guard back key v.mem →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  have vecGap := (vec.away.mono frame.inside).reads
  obtain ⟨pc0, r0, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨⟨pc1, r1, m1⟩, path1, keep1, regs1, res1⟩ := checkerMeasure (ses.code h.work) room
    (hold 2 (by simp)) nine vec.read vec.even (vec.begin h.work) (vec.finish h.work) vec.small
  dsimp only at *
  have h1 := h.touch frame small keep1 fun r mem => .inl (by
    obtain rfl : r = (sp + 8, 24) := by simpa [spots] using mem
    exact checkLow_slot _ _ (by decide))
  refine .code path1 ?_
  by_cases empty : sig = []
  · rw [ite_eq_left empty] at res1
    refine none empty _ res1.1 res1.2 ((regs1 2 (by simp)).trans (hold 2 (by simp)))
      ((regs1 20 (by simp)).trans (hold 20 (by simp))) (fun j mem => ?_) h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (regs1 _ (by simp)).trans (hold _ (by simp))
  rw [ite_eq_right empty] at res1
  obtain ⟨pc1, link1, eight1, count1, size1⟩ := res1
  obtain ⟨body, last, rfl⟩ : ∃ body last, sig = body ++ [last] :=
    ⟨sig.dropLast, sig.getLast empty, (List.dropLast_append_getLast empty).symm⟩
  have len : (body ++ [last]).length = body.length + 1 := by simp
  have short := vec.small
  rw [len] at short limit count1 size1
  have hold1 : CheckHold g sp checker version script cell r1 := fun j mem => by
    refine Eq.trans ?_ (hold j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact eight1 | exact regs1 _ (by simp)
  refine createBlock (g := r1) (m := m1) ses frame (by decide)
    ⟨pc1, rfl, link1, hold1 2 (by simp), fun _ _ => rfl⟩ (by decide) h1.work h1.trail
    ⟨_, by simp, callRange_low.trans checkLow_range⟩ count1 (by omega)
    (by unfold heapLimit; omega) fun u2 site2 some2 keep2 work2 trail2 => ?_
  have h2 := h1.step (more := [(u2.regs 10, body.length + 1)]) frame small keep2 work2 trail2
    fun r mem => .inl (List.mem_singleton.mp mem ▸ callRange_low)
  obtain ⟨pc2, r2, m2⟩ := u2
  obtain ⟨rfl, top2, kept2⟩ := site2
  dsimp only at *
  have hold2 : CheckHold g sp checker version script cell r2 := fun j mem => by
    refine Eq.trans ?_ (hold1 j mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact top2.trans (hold1 2 (by simp)).symm | exact kept2 _ (by simp [CoreSha.saved])
  generalize block : r2 10 = a at *
  have own2 : (a, body.length + 1) ∈ S :: ([(a, body.length + 1)] ++ mine) := by simp
  have dst := ses.writable work2 (r := (a, body.length + 1)) ⟨_, own2, .refl⟩
  have srcRead := vec.readData
  obtain ⟨⟨pc3, r3, m3⟩, path3, heap3, keep3, first3, stop3, regs3, nine3, seven3, res3⟩ :=
    checkerPlace (sig := body ++ [last]) (ses.code work2) room top2
      ((kept2 9 (by simp [CoreSha.saved])).trans ((regs1 9 (by simp)).trans nine)) vec.read
      vec.even vecGap (vec.begin work2) (vec.finish work2)
      ((kept2 21 (by simp [CoreSha.saved])).trans (size1.trans (by rw [len]))) (by simp)
      vec.small block (span_head dst (by simp)) (span_head srcRead (by simp))
  dsimp only at *
  rw [len] at stop3 seven3 res3 srcRead
  have hold3 : CheckHold g sp checker version script cell r3 := fun j mem =>
    (regs3 j (by simpa using mem)).trans (hold2 j mem)
  refine .code path3 ?_
  have h3 := h2.touch frame small keep3 fun r mem => .inl (by
    obtain rfl : r = (sp + 8, 24) := by simpa [spots] using mem
    exact checkLow_slot _ _ (by decide))
  have data3 := vec.contents h3.work
  rw [len] at data3
  have blockAway (o : Word) (fit : (o + BitVec.ofNat 64 61440).toNat + 8 ≤ 61440 + 224) :
      Apart (a, body.length + 1) (sp + o, 8) :=
    (h3.work.away _ (by simp)).mono_right (frame.slot o 8 fit)
  by_cases one : body.length + 1 = 1
  · obtain rfl : body = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [ite_eq_left one] at res3
    obtain ⟨pc3, mem3⟩ := res3
    subst pc3
    have keep4 : Changes [(a, 1)] heap3 m3 := by
      rw [mem3]
      exact storeLE_changes
    have h4 := h3.touch frame small keep4 fun r mem => .inr ⟨(a, 1), by simp, by
      rw [List.mem_singleton.mp mem]; exact .refl⟩
    obtain ⟨⟨pc5, r5, m5⟩, path5, pc5, mem5, regs5⟩ := checkerJoin (r := r3) (ses.code h4.work)
    dsimp only at *
    subst mem5
    refine .code path5 (next [] last a rfl _ pc5 (fun j mem => (regs5 j ?_).trans (hold3 j mem))
      ⟨some2, (regs5 9 (by simp [CoreSha.saved])).trans nine3,
        (regs5 23 (by simp [CoreSha.saved])).trans seven3,
        (keep4.read (.single (blockAway 8#64 (by decide)).reads)).trans first3,
        (keep4.read (.single (blockAway 24#64 (by decide)).reads)).trans stop3, ?_⟩ h4)
    · simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      omega
    · have byte := slice_byte data3 (i := 0) (by simp)
      have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
      rw [zero] at byte
      dsimp only
      rw [mem3]
      refine (slice_one _ _).trans ?_
      simp [storeLE, readLE, byte]
  · rw [ite_eq_right one] at res3
    obtain ⟨pc3, link3, mem3, dst3, src3, count3⟩ := res3
    subst mem3
    have callS : Part (callRange sp) S := frame.scratch (by decide) _ (by simp)
    refine transfer (sp := sp) (g := r3) (m := m3) (s := .move) ses frame (by decide)
      ⟨pc3, rfl, link3, hold3 2 (by simp), fun _ _ => rfl⟩ (by decide) (.inl rfl) h3.work
      h3.trail ⟨_, by simp, callRange_low.trans checkLow_range⟩ dst3 src3 count3 (by omega)
      srcRead (by have := vec.awayData.mono callS; rwa [len] at this) ⟨_, own2, .refl⟩
      ((h3.work.away _ (by simp)).mono_right callS).symm ⟨(a, body.length + 1), by simp, .refl⟩
      fun v site4 keep4 same4 _ work4 trail4 => ?_
    have h4 := h3.touch frame small keep4 fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨_, by simp, .refl⟩
      · exact .inl callRange_low
    have clear (o : Word) (fit : (o + BitVec.ofNat 64 61440).toNat + 8 ≤ 61440 + 224)
        (far : Apart (callRange sp) (sp + o, 8)) :
        Clear [(a, body.length + 1), callRange sp] (sp + o) 8 :=
      Clear.apart (r := (sp + o, 8)) fun r mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact blockAway o fit
        · exact far
    refine next body last a rfl v site4.pc (fun j mem => ?_)
      ⟨some2, (site4.kept 9 (by simp [CoreSha.saved])).trans nine3,
        (site4.kept 23 (by simp [CoreSha.saved])).trans seven3,
        (keep4.read (clear 8#64 (by decide) ?_)).trans first3,
        (keep4.read (clear 24#64 (by decide) ?_)).trans stop3,
        (moved_argument (by omega) same4).trans data3⟩ h4
    · refine Eq.trans ?_ (hold3 j mem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | mem
      · exact site4.top.trans (hold3 2 (by simp)).symm
      · exact site4.kept j (by
          simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false]; omega)
    · exact SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (8#64, 8)) (by decide)
    · exact SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (24#64, 8)) (by decide)

end BtcLean.Impl.ISA.RV64.CoreSpend

import BtcLean.Impl.ISA.RV64.FetchAllCalls
import BtcLean.Impl.ISA.RV64.SigHashesScan

/-!
  # The blocks of btcd's fetchPrevOuts on RV64

  fetchPrevOuts makes a table with one pointer for each input. The loop copies
  the outpoint of an input to its arguments, calls the fetcher and stores the
  answer. Each block between two calls is symbolic.

  Checked claims:
  * The function asks for a table with the number of inputs.
  * It stores the answers in the order of the inputs.
  * It returns the table and its length.
-/

namespace BtcLean.Impl.ISA.RV64.FetchAll

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.SigHashes (counter eightfold nextRow lined_word transferTo)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev fetch : Word := btcdRV64FetchPrevOutsBase

/-- The parts of the stack that the function may change: its frame, and the
spill slots of the caller. -/
abbrev fetchArea : List (Nat × Nat) := [(0, 144), (152, 24)]

/-- The words of the frame during the allocation. -/
abbrev askFields (link tx itab obj n : Word) : Fields :=
  [(96, 8, n), (152, 8, tx), (160, 8, itab), (168, 8, obj), (0, 8, link)]

/-- The words that the loop keeps. -/
abbrev loopFields (link itab obj n q : Word) : Fields :=
  [(96, 8, n), (120, 8, n), (136, 8, q), (160, 8, itab), (168, 8, obj), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InFetch := ReadyIn 176 fetchArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx itab obj n rows row q method out : Word}
  {D depth cost k : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The prologue saves the arguments and asks for the table. -/
theorem fetchEnter (code : Linked p I start (fetch, btcdRV64FetchPrevOuts))
    (h : GoLocals writerAssert p H ⟨S, D, 32⟩ g I start start [(8, 24)] [] 0 s.mem)
    (deep : 144 ≤ D) (pc : s.pc = fetch) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (r10 : s.regs 10 = tx) (r11 : s.regs 11 = itab)
    (r12 : s.regs 12 = obj) (some : itab ≠ 0)
    (cell : DataAccess p.readable (tx + 16) 8 ∧
      ∀ m, GoFrame p H ⟨S - word 144, D - 144, 176⟩ g I start m → readLE m (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      InFetch p H (S - word 144) g (D - 144) I start start btcdRV64MakeSliceTrampolineBase
        (askFields link tx itab obj n) 0 u ∧ u.regs 1 = fetch + 72 ∧ u.regs 10 = rowType.1 ∧
        u.regs 11 = n ∧ u.regs 12 = n := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 144, D - 144, 176⟩ g I start start fetchArea []
      0 s.mem := h.deeper (k := 144) deep rfl
  have base : S + -144 = S - word 144 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -16).toNat = S.toNat - 16 := by
    rw [show S + -16 = S - word 16 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [r11]
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(0, 8, link)]) fun _ => .tail _
  rv_window text ex
  simp only [r12]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have seat := seat.forget (l' := [(0, 8, link)]) fun _ => .tail _
  rv_window text ex
  rw [ite_eq_right (by simpa [r11] using some)]
  rv_window text ex
  simp only [r10]
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [r12]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [r11]
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  simp only [r10, cell.2 _ seat.frame]
  refine ⟨cell.1, put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, rfl, rfl⟩

/-- The registers at the test of the loop. -/
structure LoopRegs (q rows n : Word) (k : Nat) (s : State) : Prop where
  /-- The table. -/
  table : s.regs 10 = q
  /-- The index of the next input. -/
  index : s.regs 7 = word k
  /-- The number of inputs. -/
  count : s.regs 5 = n
  /-- The place of the pointer to the next input. -/
  rows : s.regs 6 = rows + word (8 * k)

/-- With the table in place, the function loads the slice of the inputs. -/
theorem fetchTable (code : Linked p I start (fetch, btcdRV64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (fetch + 72) (askFields link tx itab obj n) cost s)
    (r10 : s.regs 10 = q)
    (base : DataAccess p.readable (tx + 8) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m → readLE m (tx + 8) 8 = rows)
    (cell : DataAccess p.readable (tx + 16) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m → readLE m (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (fetch + 124) (loopFields link itab obj n q) cost u ∧
        LoopRegs q rows n 0 u := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, r10]
  refine put h.locals code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a0 : readLE m1 (sp + 152) 8 = tx := seat.holds (152, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, base.2 _ seat.frame, cell.2 _ seat.frame]
  refine ⟨seat.frame.get (by dsimp only; decide), base.1, cell.1,
    put seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    ⟨r10, rfl, rfl, (BitVec.add_zero _).symm⟩⟩

/-- The words that the loop keeps until the call. -/
abbrev askedFields (link itab obj n q cell method : Word) (k : Nat) : Fields :=
  (112, 8, method) :: (128, 8, cell) :: (104, 8, word k) :: loopFields link itab obj n q

/-- The function copies the outpoint of the next input to its frame and loads
the method of the fetcher. -/
theorem fetchCopy (code : Linked p I start (fetch, btcdRV64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (fetch + 124) (loopFields link itab obj n q) cost s)
    (regs : LoopRegs q rows n k s) (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : DataAccess p.readable (rows + word (8 * k)) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m → readLE m (rows + word (8 * k)) 8 = row)
    (span : Span (fun x => p.readable x ∧ I x) row 36) (lined : row.toNat % 4 = 0)
    (slot : DataAccess p.readable (itab + 24) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m → readLE m (itab + 24) 8 = method) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (fetch + 222)
        (askedFields link itab obj n q (rows + word (8 * k)) method k) cost u ∧
        u.regs 6 = sp + word 60 ∧
        ∀ j, j < 36 → u.mem (sp + word 60 + word j) = start (row + word j) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [regs.count, regs.index, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [h.stack, regs.index]
  refine put h.locals code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, regs.rows]
  refine put seat code 128 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have frame := seat.frame
  rv_window text ex
  simp only [regs.rows, cell.2 _ frame, h.stack]
  refine ⟨cell.1, ?_⟩
  have read : Span p.readable row 36 := span.mono fun _ h => h.1
  have write : Span p.writable (sp + word 60) 36 :=
    frame.held.high frame.held.write (by dsimp only; decide)
  have safe := frame.apart code.2.1 (off := 60) (k := 36) (by dsimp only; decide)
  have gap := frame.apart (span.mono fun _ h => h.2) (off := 60) (k := 36)
    (by dsimp only; decide)
  have even : row.toNat % 4 = 0 ∧ (sp + word 60).toNat % 4 = 0 := by
    have align := frame.aligned
    refine ⟨lined, ?_⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    dsimp only at align
    omega
  have initial : Core.Copy.Prefix m2 m2 row (sp + word 60) 36 0 := Core.Copy.start
  have first_ := transferTo (r := put (put (put (put s.regs 5 row) 6 (sp + 60)) 7 row) 5
    (BitVec.signExtend 64 (BitVec.truncate 32 (readLE m2 row 4)))) (pc := fetch + 150#64)
    (post := fun u =>
      InFetch p H sp g depth I start first (fetch + 222)
        (askedFields link itab obj n q (rows + word (8 * k)) method k) cost u ∧
        u.regs 6 = sp + word 60 ∧
        ∀ j, j < 36 → u.mem (sp + (word 60 + word j)) = start (row + word j))
    initial text safe read write even gap fun mem image copied => ?_
  · simpa using first_
  iterate 8
    rv_window image ex
    refine transferTo copied text safe read write even gap fun mem image copied => ?_
  have moved := Changes.framed (rs := [(sp + word 60, 36)]) copied.1 (List.mem_singleton_self _)
  have seat := seat.step (os := []) (rs := [(60, 36)]) (more := 0)
    (frame.own (rs := GoLocals.parts _ [(60, 36)]) (l := 60) (n := 36)
      (by dsimp only; decide) ⟨_, List.mem_singleton_self _, .refl _⟩ moved)
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ [(60, 36)], r.1 + r.2 ≤ 176; decide)
  have a0 : readLE mem (sp + 160) 8 = itab := seat.holds (160, 8, _) (by simp)
  rv_window image ex
  simp only [h.stack, a0, slot.2 _ seat.frame]
  have last := seat.save (w := method) 112 8 (of_decide_eq_true rfl) (by decide)
    (by dsimp only; decide) (Scan.read_eight _ _ _)
  refine ⟨seat.frame.get (by dsimp only; decide), slot.1,
    last.frame.grant (o := 112) (n := 8) (by dsimp only; decide),
    _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, last⟩, rfl, fun j lt => ?_⟩
  have apart := frame.clear (off := 60) (l := 112) (n := 8) (k := 36) (.inr (by decide))
    (by dsimp only; decide) (by dsimp only; decide) j lt
  rw [← BitVec.add_assoc]
  refine Eq.trans ?_ ((copied.2 j lt).trans (frame.same _ (span.2 j lt).2))
  change storeLE 8 mem (sp + word 112) method (sp + word 60 + word j) = _
  exact ite_eq_right (Nat.not_lt.mpr apart)

/-- The function copies the outpoint to its arguments and calls the fetcher. -/
theorem fetchCall (code : Linked p I start (fetch, btcdRV64FetchPrevOuts)) {cell : Word}
    (h : InFetch p H sp g depth I start first (fetch + 222)
      (askedFields link itab obj n q cell method k) cost s) (r6 : s.regs 6 = sp + word 60)
    (even : method &&& ~~~1 = method) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first method (askedFields link itab obj n q cell method k)
        cost u ∧ u.regs 1 = fetch + 306 ∧ u.regs 10 = obj ∧
        ∀ j, j < 36 → u.mem (sp + word 8 + word j) = s.mem (sp + word 60 + word j) := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  have read : Span p.readable (s.regs 6) 36 := by
    rw [r6]
    exact frame.held.high frame.held.read (by dsimp only; decide)
  have write : Span p.writable (sp + word 8) 36 :=
    frame.held.high frame.held.write (by dsimp only; decide)
  have safe := frame.apart code.2.1 (off := 8) (k := 36) (by dsimp only; decide)
  have gap : DisjointRead (sp + word 8) 36 (s.regs 6) 36 := by
    rw [r6]
    exact frame.clear (.inl (by decide)) (by dsimp only; decide) (by dsimp only; decide)
  have even' : (s.regs 6).toNat % 4 = 0 ∧ (sp + word 8).toNat % 4 = 0 := by
    have align := frame.aligned
    rw [r6]
    constructor
    all_goals
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      dsimp only at align
      omega
  have initial : Core.Copy.Prefix s.mem s.mem (s.regs 6) (sp + word 8) 36 0 := Core.Copy.start
  have first_ := transferTo (r := put (put s.regs 7 (sp + 8)) 5
    (BitVec.signExtend 64 (BitVec.truncate 32 (readLE s.mem (s.regs 6) 4)))) (pc := fetch + 234#64)
    (post := fun u =>
      InFetch p H sp g depth I start first method (askedFields link itab obj n q cell method k)
        cost u ∧ u.regs 1 = fetch + 306 ∧ u.regs 10 = obj ∧
        ∀ j, j < 36 → u.mem (sp + (word 8 + word j)) = s.mem (sp + (word 60 + word j)))
    initial text safe read write even' gap fun mem image copied => ?_
  · simpa using first_
  iterate 8
    rv_window image ex
    refine transferTo copied text safe read write even' gap fun mem image copied => ?_
  have moved := Changes.framed (rs := [(sp + word 8, 36)]) copied.1 (List.mem_singleton_self _)
  have seat := h.locals.step (os := []) (rs := [(8, 36)]) (more := 0)
    (frame.own (rs := GoLocals.parts _ [(8, 36)]) (l := 8) (n := 36)
      (by dsimp only; decide) ⟨_, List.mem_singleton_self _, .refl _⟩ moved)
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ [(8, 36)], r.1 + r.2 ≤ 176; decide)
  have a0 : readLE mem (sp + 168) 8 = obj := seat.holds (168, 8, _) (by simp)
  have a1 : readLE mem (sp + 112) 8 = method := seat.holds (112, 8, _) (by simp)
  rv_window image ex
  simp only [h.stack, a0, a1]
  refine ⟨seat.frame.get (by dsimp only; decide), seat.frame.get (by dsimp only; decide), _,
    .refl, ⟨even, h.stack, h.thread, seat⟩, by change _ + _ = _; decide, rfl, fun j lt => ?_⟩
  have byte := copied.2 j lt
  rw [r6, BitVec.add_assoc, BitVec.add_assoc] at byte
  exact byte

/-- After the call the function finds the write barrier off. -/
theorem fetchKeep (code : Linked p I start (fetch, btcdRV64FetchPrevOuts)) {cell : Word}
    (h : InFetch p H sp g depth I start first (fetch + 306)
      (askedFields link itab obj n q cell method k) cost s) (r10 : s.regs 10 = out)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (flag : DataAccess p.readable btcdRV64Barrier 4 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 176⟩ g I start m → readLE m btcdRV64Barrier 4 = 0) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (fetch + 106)
        ((128, 8, cell) :: loopFields link itab obj n q) cost u ∧ u.mem = s.mem ∧
        u.regs 10 = out ∧ u.regs 5 = word k ∧ u.regs 7 = q + word (8 * k) ∧ u.regs 9 = q := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 104) 8 = word k := h.know (104, 8, _) (.tail _ (.tail _ (.head _)))
  have a1 : readLE s.mem (sp + 96) 8 = n := h.know (96, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 136) 8 = q := h.know (136, 8, _) (by simp)
  have small : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rv_window text ex
  simp only [h.stack, a0, a1]
  refine ⟨h.get (by decide), h.get (by decide), ?_⟩
  rw [ite_eq_right (by rw [small]; simpa using lt)]
  rv_window text ex
  rw [show fetch + 8201216#64 = btcdRV64Barrier by decide, flag.2 _ h.locals.frame,
    ite_eq_left (by decide)]
  simp only [h.stack, a2]
  have kept := h.forget (l' := (128, 8, cell) :: loopFields link itab obj n q)
    (by simp +contextual)
  refine ⟨flag.1, h.get (by decide), _, .refl, kept.goto ⟨by dsimp only; decide, h.stack,
    h.thread⟩ rfl, rfl, r10, rfl, ?_, rfl⟩
  change (word k <<< 3) + q = _
  rw [eightfold]
  exact BitVec.add_comm _ _

/-- The function stores the answer in the table. -/
theorem fetchStore {N : Nat} (code : Linked p I start (fetch, btcdRV64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (fetch + 106)
      ((128, 8, rows + word (8 * k)) :: loopFields link itab obj n q) cost s)
    (r10 : s.regs 10 = out) (r5 : s.regs 5 = word k) (r7 : s.regs 7 = q + word (8 * k))
    (r9 : s.regs 9 = q) (lined : q.toNat % 8 = 0)
    (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(q, 8 * N)]) (lt : k < N) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (fetch + 124) (loopFields link itab obj n q) cost u ∧
        LoopRegs q rows n (k + 1) u ∧ u.mem = storeLE 8 s.mem (q + word (8 * k)) out := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have writes : Changes [(q, 8 * N)] s.mem (storeLE 8 s.mem (q + word (8 * k)) out) :=
    .store (List.mem_singleton_self _) (by omega) rfl _ _
  have seat := h.locals.object own writes
  rv_window text ex
  simp only [r10, r7]
  refine ⟨⟨lined_word lined (by omega), object.write.field (8 * k) 8 (by dsimp only; omega)⟩, ?_⟩
  have text := code.now seat.frame
  have a1 : readLE _ (sp + 120) 8 = n := seat.holds (120, 8, _) (by simp)
  have a2 : readLE _ (sp + 128) 8 = rows + word (8 * k) := seat.holds (128, 8, _) (.head _)
  rv_until text ex 124
  simp only [h.stack, a1, a2, r5, r9]
  exact ⟨seat.frame.get (by dsimp only; decide), seat.frame.get (by dsimp only; decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun _ => .tail _⟩,
    ⟨rfl, (BitVec.ofNat_add k 1).symm, rfl, nextRow _ _⟩, rfl⟩

/-- After the last input the function returns the table. -/
theorem fetchDone (code : Linked p I start (fetch, btcdRV64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (fetch + 124) (loopFields link itab obj n q) cost s)
    (regs : LoopRegs q rows n k s) (last : word k = n) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => (u.pc = link ∧ u.regs 2 = sp + word 144 ∧ u.regs 27 = g) ∧
      u.mem = s.mem ∧ u.regs 10 = q ∧ u.regs 11 = n ∧ u.regs 12 = n := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = n := h.know (96, 8, _) (by simp)
  obtain ⟨get, a1⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  rw [ite_eq_left (by rw [regs.index, regs.count, last, decide_eq_true_iff])]
  rv_window text ex
  simp only [h.stack, a0, a1]
  exact ⟨h.get (by decide), get, ⟨even, rfl, h.thread⟩, trivial, regs.table, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.FetchAll

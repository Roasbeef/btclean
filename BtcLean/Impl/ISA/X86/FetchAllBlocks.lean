import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.FetchAllCalls
import BtcLean.Impl.ISA.X86.FetchPrevOutCopy

/-!
  # The blocks of btcd's fetchPrevOuts on x86-64

  fetchPrevOuts makes a table with one pointer for each input. The loop copies
  the outpoint of an input to its arguments, calls the fetcher and stores the
  answer. Each block between two calls is symbolic.

  Checked claims:
  * The function asks for a table with the number of inputs.
  * It passes the outpoints of the inputs in their order.
  * It returns the table and its length.
-/

namespace BtcLean.Impl.ISA.X86.FetchAll

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigHashes (counter eightfold)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev fetch : Word := btcdAMD64FetchPrevOutsBase

/-- The parts of the stack that the function may change: its frame, and the
spill slots above the return address. -/
abbrev fetchArea : List (Nat × Nat) := [(0, 144), (144, 24)]

/-- The words of the frame during the allocation. -/
abbrev askFields (link tx itab obj n : Word) : Fields :=
  [(88, 8, n), (144, 8, tx), (152, 8, itab), (160, 8, obj), (136, 8, link)]

/-- The words that the loop keeps. -/
abbrev loopFields (link itab obj n rows q : Word) : Fields :=
  [(88, 8, n), (104, 8, n), (112, 8, rows), (120, 8, q), (152, 8, itab), (160, 8, obj),
    (136, 8, link)]

/-- The state of the function in its frame. -/
abbrev InFetch := ReadyIn 168 fetchArea

variable {p : Permissions} {H : GoHeap} {S sp g link tx itab obj n rows row q method out : Word}
  {D depth cost k : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The prologue saves the arguments and asks for the table. -/
theorem fetchEnter (user : Canonical p) (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : GoLocals writerAssert p H ⟨S, D, 24⟩ g I start start [(0, 24)] [] 0 s.mem)
    (deep : 152 ≤ D) (call : Calls fetch link S g s) (r0 : s.regs 0 = tx) (r3 : s.regs 3 = itab)
    (r1 : s.regs 1 = obj) (some : itab ≠ 0)
    (cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8) (count : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      InFetch p H (S - word 144) g (D - 144) I start start
        (Calls btcdAMD64MakeSliceBase (fetch + 92) (S - word 144) g) (askFields link tx itab obj n)
        0 u ∧ u.regs 0 = btcdAMD64TxOutPointerTypeBase ∧ u.regs 3 = n ∧ u.regs 1 = n := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have bp : S - 8 - 8 = S - word 144 + word 128 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 144, D - 144, 168⟩ g I start start fetchArea
      [(136, 8, link)] 0 s.mem := opened call h 144 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  have less : (S - 8 + -8).toNat = S.toNat - 16 := by
    rw [show S - 8 + -8 = S - word 16 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine Taproot.put user low code 128 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(136, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, r3]
  refine Taproot.put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have seat := seat.forget (l' := [(136, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, r1]
  refine Taproot.put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  have seat := seat.forget (l' := [(136, 8, link)]) fun _ => .tail _
  x86_block text
  rw [ite_eq_right (by simpa [r3] using some)]
  have base : S - word 144 + (word 128 + -128) = S - word 144 := by simp only [word]; bv_decide
  x86_block text
  simp only [zeroAdd, base, r0]
  refine Taproot.put user seat code 144 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, r1]
  refine Taproot.put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, r3]
  refine Taproot.put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  have size := (seat.frame.read (cell.mono fun _ h => h.2)).trans count
  x86_block text
  simp only [zeroAdd, r0, size]
  refine ⟨user.read (cell.mono fun _ h => h.1), Taproot.put user seat code 88 8
    (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_⟩
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) (by omega) (enters% run) (by decide), rfl, rfl, rfl⟩

/-- The registers at the test of the loop. -/
structure LoopRegs (q rows n : Word) (k : Nat) (s : State) : Prop where
  /-- The table. -/
  table : s.regs 0 = q
  /-- The index of the next input. -/
  index : s.regs 1 = word k
  /-- The number of inputs. -/
  count : s.regs 2 = n
  /-- The pointers to the inputs. -/
  rows : s.regs 6 = rows

/-- With the table in place, the function loads the slice of the inputs. -/
theorem fetchTable (user : Canonical p) (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (Runs (fetch + 92) sp g)
      (askFields link tx itab obj n) cost s) (r0 : s.regs 0 = q)
    (cell : Span (fun x => p.readable x ∧ I x) (tx + 8) 16)
    (base : readLE start (tx + 8) 8 = rows) (count : readLE start (tx + 16) 8 = n) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (Runs (fetch + 160) sp g)
        (loopFields link itab obj n rows q) cost u ∧ LoopRegs q rows n 0 u := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have g0 := cell.field 0 8 (by decide)
  have g1 := cell.field 8 8 (by decide)
  rw [show tx + 8 + word 0 = tx + 8 from BitVec.add_zero _] at g0
  rw [show tx + 8 + word 8 = tx + 16 by simp only [word]; bv_decide] at g1
  x86_block text
  simp only [zeroAdd, run.stack, r0]
  refine Taproot.put user h.locals code 120 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a0 : readLE m1 (sp + 144) 8 = tx := seat.holds (144, 8, _) (by simp)
  have t0 := (seat.frame.read (g0.mono fun _ h => h.2)).trans base
  x86_block text
  simp only [zeroAdd, run.stack, a0, t0]
  refine ⟨view user (o := 144) (n := 8) seat.frame (by change _ ≤ 168; decide),
    user.read (g0.mono fun _ h => h.1), Taproot.put user seat code 112 8
    (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  have t1 := (seat.frame.read (g1.mono fun _ h => h.2)).trans count
  x86_block text
  simp only [zeroAdd, run.stack, t1]
  refine ⟨user.read (g1.mono fun _ h => h.1), Taproot.put user seat code 104 8
    (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_⟩
  x86_block text 160
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    seat.forget (by simp)⟩, ⟨r0, rfl, rfl, rfl⟩⟩

local macro "at_" : tactic => `(tactic| (simp only [word]; bv_decide))

/-- The function copies the outpoint of the next input to its arguments and
calls the fetcher. -/
theorem fetchAsk (user : Canonical p) (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (Runs (fetch + 160) sp g)
      (loopFields link itab obj n rows q) cost s) (regs : LoopRegs q rows n k s)
    (deep : 8 ≤ depth) (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (rows + word (8 * k)) 8)
    (at_ : readLE start (rows + word (8 * k)) 8 = row)
    (span : Span (fun x => p.readable x ∧ I x) row 36)
    (slot : Span (fun x => p.readable x ∧ I x) (itab + 24) 8)
    (entry : readLE start (itab + 24) 8 = method) (canonical : method.toNat < 2 ^ 47) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (Calls method (fetch + 264) sp g)
        ((96, 8, word k) :: loopFields link itab obj n rows q) cost u ∧ u.regs 0 = obj ∧
        ∀ j, j < 36 → u.mem (sp + word j) = start (row + word j) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift : rows + (word k <<< 3) = rows + word (8 * k) := by rw [eightfold]
  x86_block text
  rw [ite_eq_right (by
    rw [regs.index, regs.count, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, run.stack, regs.index]
  refine Taproot.put user h.locals code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a0 := (seat.frame.read (cell.mono fun _ h => h.2)).trans at_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, regs.index, regs.rows, shift, a0]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  have frame := seat.frame
  have write : UserSpan p.writable (sp + word 52) 36 :=
    user.write (frame.held.high frame.held.write (by change _ ≤ 168; decide))
  have read : UserSpan p.readable row 36 := user.read (span.mono fun _ h => h.1)
  have safe := frame.apart code.2.1 (off := 52) (k := 36) (by change _ ≤ 168; decide)
  have gap := frame.apart (span.mono fun _ h => h.2) (off := 52) (k := 36)
    (by change _ ≤ 168; decide)
  refine FetchPrevOut.transferVector (dst := sp + word 52) (o := 0) text safe read write gap
    .start (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image one => ?_
  x86_block image
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp + word 52) (o := 16) text safe read write gap
    one (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image two => ?_
  x86_block image 211
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp + word 52) (o := 20) text safe read write gap
    two (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image three => ?_
  have copied := three.all (by omega)
  have seat' := seat.step (os := []) (rs := [(52, 36)]) (more := 0)
    (frame.own (rs := [] ++ GoLocals.parts _ [(52, 36)]) (l := 52) (n := 36)
      (by change _ ≤ 168; decide) ⟨_, List.mem_singleton_self _, .refl _⟩ copied.changes)
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ [(52, 36)], r.1 + r.2 ≤ 168; decide)
  have text := code.now seat'.frame
  have a1 : readLE out (sp + 152) 8 = itab := seat'.holds (152, 8, _) (by simp)
  have a2 := (seat'.frame.read (slot.mono fun _ h => h.2)).trans entry
  x86_block text
  simp only [zeroAdd, run.stack, a1, a2]
  refine ⟨view user (o := 152) (n := 8) seat'.frame (by change _ ≤ 168; decide),
    user.read (slot.mono fun _ h => h.1), ?_⟩
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have write' : UserSpan p.writable sp 36 := by
    have := user.write (frame.held.high (off := 0) frame.held.write (n := 36)
      (by change _ ≤ 168; decide))
    rwa [zero] at this
  have read' : UserSpan p.readable (sp + word 52) 36 :=
    view user (o := 52) (n := 36) seat'.frame (by change _ ≤ 168; decide)
  have safe' := frame.apart code.2.1 (off := 0) (k := 36) (by change _ ≤ 168; decide)
  have gap' := frame.clear (off := 52) (l := 0) (n := 36) (k := 36) (.inl (by decide))
    (by change _ ≤ 168; decide) (by change _ ≤ 168; decide)
  dsimp only at safe' gap'
  rw [zero] at safe' gap'
  refine FetchPrevOut.transferVector (dst := sp) (src := sp + word 52) (o := 0) text safe' read'
    write' gap' .start (by decide) (by decide) (by at_) (by at_) (by at_) (by at_)
    fun out' image one => ?_
  x86_block image
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp) (src := sp + word 52) (o := 16) text safe' read'
    write' gap' one (by decide) (by decide) (by at_) (by at_) (by at_) (by at_)
    fun out' image two => ?_
  x86_block image
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp) (src := sp + word 52) (o := 20) text safe' read'
    write' gap' two (by decide) (by decide) (by at_) (by at_) (by at_) (by at_)
    fun out' image three => ?_
  have again := three.all (by omega)
  have last := seat'.step (os := []) (rs := [(0, 36)]) (more := 0)
    (seat'.frame.own (rs := [] ++ GoLocals.parts _ [(0, 36)]) (l := 0) (n := 36)
      (by change _ ≤ 168; decide) ⟨_, List.mem_singleton_self _, .refl _⟩
      (by dsimp only; rw [zero]; exact again.changes))
    (fun _ no => by cases no) (of_decide_eq_true rfl) (by decide)
    (by change ∀ r ∈ [(0, 36)], r.1 + r.2 ≤ 168; decide)
  have a3 : readLE out' (sp + 160) 8 = obj := last.holds (160, 8, _) (by simp)
  x86_block image
  simp only [zeroAdd, run.stack, a3]
  refine ⟨view user (o := 160) (n := 8) last.frame (by change _ ≤ 168; decide),
    below user last.frame deep, canonical, _, .refl,
    .asked last deep ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩ (by decide), rfl,
    fun j lt => ?_⟩
  refine Eq.trans ?_ ((again.bytes j lt trivial).trans ((copied.bytes j lt trivial).trans
    (frame.same _ (span.2 j lt).2)))
  have own := (last.frame.slot (off := 0) (k := 36) (by change _ ≤ 168; decide)).2 j lt
  dsimp only at own
  rw [zero] at own
  exact (pushed last.frame deep).kept _ own fun _ no => by cases no

/-- After the call the function finds the write barrier off. -/
theorem fetchKeep (user : Canonical p) (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (Runs (fetch + 264) sp g)
      ((96, 8, word k) :: loopFields link itab obj n rows q) cost s) (r0 : s.regs 0 = out)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (flag : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4)
    (quiet : readLE start btcdAMD64Barrier 4 = 0) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (Runs (fetch + 140) sp g)
        (loopFields link itab obj n rows q) cost u ∧ u.mem = s.mem ∧ u.regs 0 = out ∧
        u.regs 1 = word k ∧ u.regs 2 = q := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = word k := h.know (96, 8, _) (.head _)
  have a1 : readLE s.mem (sp + 88) 8 = n := h.know (88, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 120) 8 = q := h.know (120, 8, _) (by simp)
  have a3 := (h.locals.frame.read (flag.mono fun _ h => h.2)).trans quiet
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1]
  refine ⟨h.get user (by decide), h.get user (by decide), ?_⟩
  have small : (word k).toNat = k := Nat.mod_eq_of_lt (by omega)
  rw [ite_eq_right (by rw [small]; simpa using lt)]
  x86_block text
  rw [show fetch + (279#64 + (7#64 + 8758866)) = btcdAMD64Barrier from rfl, a3,
    ite_eq_right (by decide)]
  refine ⟨user.read (flag.mono fun _ h => h.1), ?_⟩
  x86_block text 140
  simp only [zeroAdd, run.stack, a2]
  exact ⟨h.get user (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.locals.forget (by simp +contextual)⟩, rfl,
    r0, rfl, rfl⟩

/-- The function stores the answer in the table. -/
theorem fetchStore {N : Nat} (user : Canonical p)
    (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (Runs (fetch + 140) sp g)
      (loopFields link itab obj n rows q) cost s) (r0 : s.regs 0 = out)
    (r1 : s.regs 1 = word k) (r2 : s.regs 2 = q)
    (own : GoLocals.Fresh p H ⟨sp, depth, 168⟩ I first s.mem [(q, 8 * N)]) (lt : k < N) :
    CheckedArrives p s fun u =>
      InFetch p H sp g depth I start first (Runs (fetch + 160) sp g)
        (loopFields link itab obj n rows q) cost u ∧ LoopRegs q rows n (k + 1) u ∧
        u.mem = storeLE 8 s.mem (q + word (8 * k)) out := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨object, free⟩ := own _ (List.mem_singleton_self _)
  have shift : q + (word k <<< 3) = q + word (8 * k) := by rw [eightfold]
  have writes : Changes [(q, 8 * N)] s.mem (storeLE 8 s.mem (q + word (8 * k)) out) :=
    .store (List.mem_singleton_self _) (by omega) rfl _ _
  have seat := h.locals.object own writes
  x86_block text
  simp only [zeroAdd, addZero, r0, r1, r2, shift]
  refine ⟨user.write (object.write.field (8 * k) 8 (by dsimp only; omega)), ?_⟩
  have text := code.now seat.frame
  have a1 : readLE _ (sp + 104) 8 = n := seat.holds (104, 8, _) (by simp)
  have a2 : readLE _ (sp + 112) 8 = rows := seat.holds (112, 8, _) (by simp)
  x86_block text 160
  simp only [zeroAdd, run.stack, a1, a2]
  exact ⟨view user (o := 104) (n := 8) seat.frame (by change _ ≤ 168; decide),
    view user (o := 112) (n := 8) seat.frame (by change _ ≤ 168; decide),
    by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, seat⟩,
    ⟨r2, by change s.regs 1 + 1 = _; rw [r1]; exact (BitVec.ofNat_add k 1).symm, rfl, rfl⟩, rfl⟩

/-- After the last input the function returns the table. -/
theorem fetchDone (user : Canonical p) (code : Linked p I start (fetch, btcdAMD64FetchPrevOuts))
    (h : InFetch p H sp g depth I start first (Runs (fetch + 160) sp g)
      (loopFields link itab obj n rows q) cost s) (regs : LoopRegs q rows n k s)
    (last : k = n.toNat) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧ u.mem = s.mem ∧
      u.regs 0 = q ∧ u.regs 3 = n ∧ u.regs 1 = n := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have small : (word k).toInt = n.toInt := by
    rw [last, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have a0 : readLE s.mem (sp + 88) 8 = n := h.know (88, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 136) 8 = link := h.know (136, 8, _) (by simp)
  x86_block text
  rw [ite_eq_left (by rw [regs.index, regs.count, small]; simp)]
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  have up : sp - -128 = sp + 128 := by bv_decide
  have next : sp - -128 + 8 = sp + 136 := by bv_decide
  rw [next, up, a1]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide), canonical,
    ⟨rfl, by change sp + 128 + 16 = _; simp only [word]; bv_decide, run.thread, run.low,
      run.high⟩, regs.table, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.FetchAll

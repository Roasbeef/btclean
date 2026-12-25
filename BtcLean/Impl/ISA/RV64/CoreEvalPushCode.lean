import BtcLean.Impl.ISA.ApartReads
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode

/-!
  # The code of a push on RV64

  A push opcode copies the payload vector to the script stack. The payload
  vector itself stays in the frame for the next token.

  Checked claims:
  * `pushCode`: the code does all steps that add an element, and ends at the
    size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.beyond StackReads.beyondTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : EvalCall} {out ptr b : Word}
  {cap n len : Nat} {u : State}

/-- The registers at the size check. -/
def AtCheck (E : EvalCall) (n : Nat) (t : State) : Prop :=
  EvalSite E (evalEntry + 484) t ∧ t.regs 25 = E.altLast ∧ t.regs 26 = E.altFirst ∧
    t.regs 20 = third ∧ t.regs 12 = word n

/-- The end of the header in use as the place of the next one. -/
theorem placeNext (out : Word) (n : Nat) : placeAt out (n + 1) = placeAt out n + 24#64 := by
  rw [placeAt, placeAt, BitVec.add_assoc]
  exact congrArg (out + ·) (X86.Counts.add (24 * n) 24).symm

/-- Show that a chain of stores to the first of several objects changes only
these objects. -/
macro "rv_objects" : tactic => `(tactic| (
  refine Changes.wider ?_
  rv_fields))

/-- The new header is cleared and the block is requested. -/
theorem pushEnter (short : len ≤ 520) (hold : EvalHold E r)
    (at_ : Appending p E out cap n (E.sp + 312#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 312#64)) :
    CheckedArrives p ⟨evalEntry + 1164, r, m⟩ fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp []) m t.mem ∧ Cells t.mem E.sp [] ∧
      EvalHold E t.regs ∧ Regs [(8, placeAt out n), (20, word len)] t.regs ∧
      if len = 0 then t.pc = evalEntry + 1214 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 1214 ∧ t.regs 10 = word len := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have linked := at_.linked
  have room := ranges.room
  have source := at_.source
  have end_ := at_.sourceEnd
  have last := at_.last
  have stop := at_.stop
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  obtain ⟨write, even, vecRead, vecEven⟩ :=
    And.intro ranges.write (And.intro ranges.even (And.intro ranges.vecRead ranges.vecEven))
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1164 = Piece.loop.base + 928 by decide]
  replace end_ : readLE m (E.sp + 320#64) 8 = ptr + word len := by
    rwa [BitVec.add_assoc] at end_
  have v8 := field_access vecRead vecEven 8#64 8 (by decide) (by decide)
  have v16 := field_access vecRead vecEven 16#64 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have held : ∀ j ∈ evalKept, j ≠ 8 ∧ j ≠ 10 ∧ j ≠ 14 ∧ j ≠ 15 ∧ j ≠ 20 ∧ j ≠ 1 := by decide
  rv_steps 1 linked ex room [r2, r9, last, stop, differ]
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_steps 5 linked ex room [r2, r9, source, end_, zero, StackReads.beyond away,
      StackReads.beyondTop away, beq_self_eq_true] 980
    exact ⟨_, .refl, by rv_objects, by simp [Cells], hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply], by dsimp only; decide, rfl⟩
  · have plus := signedNonneg (n := len) (by omega)
    have differ := X86.Counts.differ ptr (n := len) (by omega) (by omega)
    rv_steps 4 linked ex room [r2, r9, source, end_, differ, StackReads.beyond away,
      StackReads.beyondTop away, X86.Counts.distance, X86.Counts.span, plus, none]
    rv_steps 2 linked ex room [plus]
    exact ⟨_, .refl, by rv_objects, by simp [Cells], hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply], by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The end of the contents and the new end of the stack are stored, and the
elements are counted. The memory `heap` contains the copied bytes. -/
private theorem pushLast (few : n ≤ 1000) (hold : EvalHold E r)
    (at_ : Appending p E out cap n (E.sp + 312#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 312#64)) (run : E.closed = 18446744073709551615#64)
    (first : readLE m (placeAt out n) 8 = b)
    (stop' : readLE m (placeAt out n + 16#64) 8 = b + word len) (r8 : r 8 = placeAt out n)
    (r15 : r 15 = b) (r20 : r 20 = word len) :
    CheckedArrives p ⟨evalEntry + 1258, r, m⟩ fun t =>
      Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b len t.mem ∧ AtCheck E (n + 1) t := by
  have regs := hold.all
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := regs
  have linked := at_.linked
  have room := ranges.room
  have last := at_.last
  have begin_ := at_.begin_
  have ratio := at_.ratio
  have alt := at_.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := at_.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have count := elements out (count := n + 1) (by omega)
  have next : out + word (24 * (n + 1)) = placeAt out n + 24#64 := placeNext out n
  rw [← BitVec.add_assoc, next, BitVec.add_assoc] at count
  obtain ⟨write, even, vecRead, vecWrite, vecEven, vecPlace, placeRatio, ratioRead⟩ :=
    And.intro ranges.write (And.intro ranges.even (And.intro ranges.vecRead (And.intro
      ranges.vecWrite (And.intro ranges.vecEven (And.intro ranges.vec (And.intro ranges.ratio
        ranges.ratioRead))))))
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1258 = Piece.loop.base + 1022 by decide]
  have v8 := field_access vecRead vecEven 8#64 8 (by decide) (by decide)
  have v0 := first_access vecRead vecEven 8 (by decide) (by decide)
  have x8 := field_access vecWrite vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have at1 : Piece.loop.base + 2798476#64 = thirdAt := by decide
  rv_steps 1 linked ex room [r2, r8, r9, r15, r20, last, begin_, StackReads.beyond away, at1]
  have ratio1 : readLE (storeLE 8 m (placeAt out n + 8#64) (b + word len)) thirdAt 8 = third :=
    (placeRatio.fieldsRight 8#64 (by decide) le_rfl).trans ratio
  dsimp only at alt altEnd
  rv_steps 1 linked ex room [r2, r9, at1, ratio1, count, alt, altEnd, StackReads.beyond away]
  rv_steps 1 linked ex room [r2] 248
  refine ⟨_, .refl, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨by dsimp only; decide, ?_⟩, rfl, rfl, rfl, rfl⟩
  · exact (Changes.store (off := 8) (List.mem_cons_self) (by decide) rfl _ _).trans
      (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)
  · rw [vecPlace.fieldsRight 8#64 (by decide) (by decide), X86.StackReads.topSkips _ (by decide)]
    exact first
  · rw [vecPlace.fields 8#64 8#64 (by decide) (by decide), X86.StackReads.eight]
  · rw [vecPlace.fields 8#64 16#64 (by decide) (by decide), X86.StackReads.skip _ _ (by decide)]
    exact stop'
  · exact X86.StackReads.eight _ _ _
  · refine hold.keep fun j mem => ?_
    by_cases closed : j = 24
    · subst closed
      exact run.symm.trans r24.symm
    · revert closed
      revert j
      simp [evalKept, put_apply]

/-- At most one byte is copied without a call. -/
private theorem pushByte (linked : Linked p m) (few : len ≤ 1) (r14 : r 14 = 1) (r11 : r 11 = ptr)
    (r15 : r 15 = b) (r20 : r 20 = word len)
    (access : len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 11040, r, m⟩ fun t => t.pc = evalEntry + 1258 ∧
      (∀ j, j ≠ 14 → j ≠ 0 → t.regs j = r j) ∧
      t.mem = if len = 1 then storeLE 1 m b (readLE m ptr 1) else m := by
  have ex := (linked.piece .mid).2
  replace linked := (linked.piece .mid).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 11040 = Piece.mid.base + 660 by decide]
  have same := X86.Counts.same (n := len) (k := 1) (by omega) (by decide)
  rw [show word 1 = 1#64 from rfl] at same
  by_cases one : len = 1
  · obtain ⟨from_, into⟩ := access one
    subst one
    have same : (word 1 == 1#64) = true := by decide
    rv_steps 3 linked ex from_ [r14, r20, r11, r15, same]
    exact ⟨_, .refl, by dsimp only; decide, by simp +contextual [put_apply], rfl⟩
  · rv_steps 2 linked ex few [r14, r20, r11, r15, same, one]
    exact ⟨_, .refl, by dsimp only; decide, by simp +contextual [put_apply],
      by simp only⟩

/-- The header receives the block, and at most one byte is copied here. -/
private theorem pushStore (few : n ≤ 1000) (short : len ≤ 520)
    (run : E.closed = 18446744073709551615#64)
    (at_ : Appending p E out cap n (E.sp + 312#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 312#64)) (hold : EvalHold E r)
    (regs : Regs [(8, placeAt out n), (20, word len)] r) (r15 : r 15 = b)
    (byte : len = 1 → SingleByte p E (placeAt out n) (E.sp + 312#64) ptr b) :
    CheckedArrives p ⟨evalEntry + 1214 + 2#64, r, m⟩ fun t =>
      if len ≤ 1 then
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
          Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧ AtCheck E (n + 1) t
      else Changes [(placeAt out n, 24)] m t.mem ∧ readLE t.mem (placeAt out n) 8 = b ∧
        readLE t.mem (placeAt out n + 16#64) 8 = b + word len ∧ EvalHold E t.regs ∧
        Regs [(8, placeAt out n), (20, word len)] t.regs ∧ t.pc = (HeapService.move).base ∧
        t.regs 1 = evalEntry + 1256 ∧ t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len := by
  have whole := at_
  have all := ranges
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  have linked := at_.linked
  have room := ranges.room
  have source := at_.source
  have end_ := at_.sourceEnd
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have write := ranges.write
  have even := ranges.even
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1214 + 2#64 = Piece.loop.base + 980 by decide]
  replace end_ : readLE m (E.sp + 320#64) 8 = ptr + word len := by
    rwa [BitVec.add_assoc] at end_
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have cond := signedOver (n := len) (k := 1) (by omega) (by decide)
  rv_steps 1 linked ex room [r2, r8, r15, r20, source, end_, StackReads.beyond away,
    StackReads.beyondTop away, X86.Counts.distance, X86.Counts.span]
  rv_steps 1 linked ex room [r2, r8, r15, r20, source, end_, StackReads.beyond away,
    StackReads.beyondTop away, X86.Counts.distance, X86.Counts.span]
  rv_steps 1 linked ex room [r2, r8, r15, r20, source, end_, StackReads.beyond away,
    StackReads.beyondTop away, X86.Counts.distance, X86.Counts.span]
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) b)
      (placeAt out n + 8#64) b) (placeAt out n + 16#64) (word len + b) := ⟨_, rfl⟩
  have built : Changes [(placeAt out n, 24)] m heap := by rw [eq]; rv_fields
  have one : readLE heap (placeAt out n) 8 = b := by rv_norm [eq]
  have two : readLE heap (placeAt out n + 16#64) 8 = b + word len := by
    rv_norm [eq]
    exact BitVec.add_comm _ _
  have end1 : readLE heap (E.sp + 320#64) 8 = ptr + word len := by
    rv_norm [eq, end_, StackReads.beyond away, StackReads.beyondTop away]
  have source1 : readLE heap (E.sp + 312#64) 8 = ptr := by
    rv_norm [eq, source, StackReads.beyond away, StackReads.beyondTop away]
  rw [← eq] at linked ⊢
  by_cases small : len ≤ 1
  · have small' := decide_eq_false (show ¬1 < len by omega)
    rv_steps 2 linked ex room [r2, end1, source1, X86.Counts.distance, X86.Counts.span, cond,
      small']
    simp only [small, ↓reduceIte]
    refine runThen (pushByte (linked := (whole.linked).changes built (by simpa using
      all.write)) small rfl rfl r15 rfl fun one => ⟨(byte one).1, (byte one).2.1⟩)
      fun ⟨pcT, rT, mT⟩ ⟨pc, same, mem⟩ => ?_
    dsimp only at pc same mem
    subst pc
    obtain ⟨atT, oneT, twoT, rest⟩ := whole.short all byte built one two small mem
    have keep (j : Nat) (off : j ∉ [0, 1, 11, 14, 20]) : rT j = r j := by
      simp only [List.mem_cons, not_or] at off
      rw [same j off.2.2.2.1 off.1]
      simp [put_apply, off]
    obtain ⟨t, path, keepT, written, check⟩ := pushLast few
      (hold.keep fun j mem => keep j (by revert mem; revert j; decide)) atT all run oneT twoT
      ((keep 8 (by decide)).trans r8) ((keep 15 (by decide)).trans r15)
      ((same 20 (by decide) (by decide)).trans rfl)
    exact ⟨t, path, (rest _ keepT).1, written, (rest _ keepT).2, check⟩
  · simp only [small, ↓reduceIte]
    have big := decide_eq_true (show 1 < len by omega)
    rv_steps 2 linked ex room [r2, r15, end1, source1, X86.Counts.distance, X86.Counts.span, cond,
      big]
    exact ⟨_, .refl, built, one, two, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, r8], by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl⟩

/-- memmove returns the start of the block. -/
private theorem pushCopied (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 1256, r, m⟩ fun t =>
      t = ⟨evalEntry + 1258, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1256 = Piece.loop.base + 1020 by decide,
    show evalEntry + 1258 = Piece.loop.base + 1022 by decide]
  rv_steps 1 linked ex linked [] 1022
  exact ⟨_, .refl, rfl⟩

/-- operator new returns the block. -/
private theorem pushTaken (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 1214, r, m⟩ fun t =>
      t = ⟨evalEntry + 1214 + 2#64, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1214 + 2#64 = Piece.loop.base + 980 by decide,
    show evalEntry + 1214 = Piece.loop.base + 978 by decide]
  rv_steps 1 linked ex linked [] 980
  exact ⟨_, .refl, rfl⟩

/-- A full stack goes to the growing insertion. -/
private theorem pushFull (hold : EvalHold E r) (room : Room p 65776 1744 0 E.sp)
    (vecRead : Span p.readable E.vec 24) (vecEven : E.vec.toNat % 8 = 0)
    (at_ : Appending p E out n n (E.sp + 312#64) ptr len m) :
    CheckedArrives p ⟨evalEntry + 1164, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 1376 ∧ t.regs 10 = E.vec ∧
      t.regs 11 = placeAt out n ∧ t.regs 12 = E.sp + 312#64 := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have linked := at_.linked
  have last := at_.last
  have stop : readLE m (E.vec + 16#64) 8 = placeAt out n := at_.stop
  have vecAt := at_.cells (24#64, 8, E.sp + 312#64) (by simp [EvalCall.cells])
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1164 = Piece.loop.base + 928 by decide]
  have v8 := field_access vecRead vecEven 8#64 8 (by decide) (by decide)
  have v16 := field_access vecRead vecEven 16#64 8 (by decide) (by decide)
  dsimp only at vecAt
  rv_steps 2 linked ex room [r2, r9, last, stop, vecAt, beq_self_eq_true]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs],
    by dsimp only; decide, rfl, rfl, rfl, rfl⟩

/-- After it the elements are counted. -/
private theorem pushGrown (few : n ≤ 1000) (hold : EvalHold E r) (room : Room p 65776 1744 0 E.sp)
    (vecRead : Span p.readable E.vec 24) (vecEven : E.vec.toNat % 8 = 0)
    (ratioRead : DataAccess p.readable thirdAt 8) (run : E.closed = 18446744073709551615#64)
    (at_ : Appending p E out cap (n + 1) (E.sp + 312#64) ptr len m) :
    CheckedArrives p ⟨evalEntry + 1376, r, m⟩ fun t => t.mem = m ∧ AtCheck E (n + 1) t := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have linked := at_.linked
  have last : readLE m (E.vec + 8#64) 8 = out + word (24 * (n + 1)) := at_.last
  have begin_ := at_.begin_
  have ratio := at_.ratio
  have alt := at_.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := at_.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
  have count := elements out (count := n + 1) (by omega)
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1376 = Piece.loop.base + 1140 by decide]
  have v8 := field_access vecRead vecEven 8#64 8 (by decide) (by decide)
  have v0 := first_access vecRead vecEven 8 (by decide) (by decide)
  have at1 : Piece.loop.base + 2798476#64 = thirdAt := by decide
  dsimp only at alt altEnd
  rv_steps 1 linked ex room [r2, r9, last, begin_, at1, ratio, count, alt, altEnd] 248
  refine ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep fun j mem => ?_⟩, rfl, rfl, rfl, rfl⟩
  by_cases closed : j = 24
  · subst closed
    exact run.symm.trans r24.symm
  · revert closed
    revert j
    simp [evalKept, put_apply]

/-- The code of a push opcode adds the payload. -/
theorem pushCode {u : State} (few : n ≤ 1000) (short : len ≤ 520)
    (run : E.closed = 18446744073709551615#64) (room : Room p 65776 1744 0 E.sp)
    (vecRead : Span p.readable E.vec 24) (vecEven : E.vec.toNat % 8 = 0)
    (ratioRead : DataAccess p.readable thirdAt 8) (site : EvalSite E (evalEntry + 1164) u) :
    AppendCode p E out cap n (E.sp + 312#64) ptr len u (evalEntry + 1214) (evalEntry + 1256)
      (evalEntry + 1376) [] [] [(8, placeAt out n), (20, word len)]
      [(8, placeAt out n), (20, word len)] [] (AtCheck E (n + 1)) := by
  have at_ : u = ⟨evalEntry + 1164, u.regs, u.mem⟩ := by rw [← site.pc]
  refine ⟨by decide, by simp [saved], fun words ranges => ?_, fun r m linked => pushTaken linked,
    fun r m b words ranges _ hold regs block byte => pushStore few short run words ranges hold regs
      block byte, fun r m b words ranges first stop hold regs block => ?_, fun full words => ?_,
    fun r m out cap words hold _ => pushGrown few hold room vecRead vecEven ratioRead run words⟩
  · rw [at_]
    exact pushEnter short site.hold words ranges
  · refine runThen (pushCopied words.linked) ?_
    rintro _ rfl
    simp only [Regs, List.forall_mem_cons] at regs
    exact pushLast few (hold.keep (by simp [evalKept, put_apply])) words ranges run first stop
      (by simpa [put_apply] using regs.1) (by simpa [put_apply] using block)
      (by simpa [put_apply] using regs.2.1)
  · subst full
    rw [at_]
    exact pushFull site.hold room vecRead vecEven words

end BtcLean.Impl.ISA.RV64.CoreEval

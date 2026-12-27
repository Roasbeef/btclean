import BtcLean.Impl.ISA.X86.InterpreterMoveGrowCode
import BtcLean.Impl.ISA.X86.InterpreterPushFit
import BtcLean.Impl.ISA.X86.InterpreterRehouse
import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # A handler moves its result onto the script stack on x86-64

  The result is a byte vector whose header is a slot of the frame. The
  called function takes over its block, so it needs no copy of the contents.
  Only a full stack needs one request for a larger outer block.

  Checked claims:
  * After the call the stack has one more element with the contents of the
    vector, and the vector in the frame is empty.
  * The other slots of the frame keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back a o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- A slot of the frame at or above the stack pointer. -/
def Upper (z : Word × Nat) : Prop := z.1.toNat + z.2 ≤ 1856

instance (z : Word × Nat) : Decidable (Upper z) := inferInstanceAs (Decidable (_ ≤ _))

/-- A slot below the stack pointer. -/
def Lower (z : Word × Nat) : Prop := 2 ^ 63 ≤ z.1.toNat ∧ z.1.toNat + z.2 ≤ 2 ^ 64

instance (z : Word × Nat) : Decidable (Lower z) := inferInstanceAs (Decidable (_ ∧ _))

/-- The two kinds of slots do not overlap. -/
theorem Upper.apart {q z : Word × Nat} (h : Upper z) (low : Lower q) : SlotsApart q z := by
  obtain ⟨q1, i⟩ := q
  obtain ⟨z1, j⟩ := z
  unfold Upper at h
  unfold Lower at low
  unfold SlotsApart
  dsimp only at *
  bv_omega

/-- An upper slot belongs to the frame. -/
theorem Upper.fit {z : Word × Nat} (h : Upper z) : (z.1 + 65760#64).toNat + z.2 ≤ 67616 := by
  unfold Upper at h
  bv_omega

/-- The function is mapped at every point of a handler's work. -/
theorem Numeric.mover (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) : MoveLinked p m :=
  ⟨(numeric.work fixed.ses h.work).2.1, numeric.moveRun⟩

/-- Every slot at or above the stack pointer that is not in `o` keeps its
value. -/
def UpperKept (E : EvalCall) (o : Word × Nat) (m heap : Memory) : Prop :=
  ∀ z, Upper z → SlotsApart o z → readLE heap (E.sp + z.1) z.2 = readLE m (E.sp + z.1) z.2

/-- Two steps together. -/
theorem UpperKept.trans {o : Word × Nat} {out' : Memory} (h : UpperKept E o m start)
    (k : UpperKept E o start out') : UpperKept E o m out' := fun z up far =>
  (k z up far).trans (h z up far)

/-- Steps in lower slots, in the slot itself and outside the frame keep the
upper slots. -/
theorem Stage.upperKept {z : Word × Nat} {rs : List (Word × Nat)} {heap : Memory}
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (keep : H.Keeps rs m heap)
    (each : ∀ r ∈ rs, Apart r S ∨ Part r (E.vec, 24) ∨
      ∃ q, r = (E.sp + q.1, q.2) ∧ (q = z ∨ Lower q)) : UpperKept E z m heap := by
  intro y up far
  refine h.slotRead fixed keep up.fit fun r mem => ?_
  rcases each r mem with away | part | ⟨q, eq, same⟩
  · exact .inl away
  · exact .inr (.inl part)
  · refine .inr (.inr ⟨q, eq, ?_⟩)
    rcases same with rfl | low
    · exact far
    · exact up.apart low

/-- Saved words keep their values during such steps. -/
theorem Stage.savedKept {z : Word × Nat} {rs : List (Word × Nat)} {heap : Memory}
    {vals : List (Word × Word)} (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (saved : Slots m E.sp vals) (keep : H.Keeps rs m heap) (up : Upper z)
    (fit : ∀ v ∈ vals, Lower (v.1, 8) ∧ (v.1 + 65760#64).toNat + 8 ≤ 67616)
    (each : ∀ r ∈ rs, Apart r S ∨ Part r (E.vec, 24) ∨
      ∃ q, r = (E.sp + q.1, q.2) ∧ (q = z ∨ ∀ v ∈ vals, SlotsApart q (v.1, 8))) :
    Slots heap E.sp vals := by
  intro v mem
  refine (h.slotRead (z := (v.1, 8)) fixed keep (fit v mem).2 fun r mem' => ?_).trans (saved v mem)
  rcases each r mem' with away | part | ⟨q, eq, same⟩
  · exact .inl away
  · exact .inr (.inl part)
  · refine .inr (.inr ⟨q, eq, ?_⟩)
    rcases same with rfl | far
    · exact (up.apart (fit v mem).1).symm
    · exact far v mem

/-- The contents of a temporary block survive steps that miss it. -/
theorem Stage.tempData {rs : List (Word × Nat)} {heap : Memory}
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (own : ∀ b ∈ scriptBlocks a c, b ∈ temp) (fits : bytes.length ≤ c) (small : c ≤ 4000000)
    (keep : H.Keeps rs m heap) (gap : ∀ r ∈ rs, ∀ b ∈ scriptBlocks a c, Apart r b)
    (data : ShaReply.argument m a (word bytes.length) = bytes) :
    ShaReply.argument heap a (word bytes.length) = bytes := by
  by_cases none : c = 0
  · obtain rfl : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ShaReply.argument, word]
  have mem : (a, c) ∈ scriptBlocks a c := by simp [blocks_some none]
  refine (keep.argument ?_ ?_).trans data
  · rw [Counts.value (by omega)]
    exact (h.tempOwned (own _ mem)).head _ fits
  · rw [Counts.value (by omega)]
    exact Clear.apart (r := (a, bytes.length)) fun r mem' =>
      (gap r mem' _ mem).mono_right (Part.head fits)

/-- What the function has to establish before its epilogue. -/
def MoveDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall) (mine : List (Word × Nat))
    (k n : Nat) (old : Word) (room : Nat) (last : List UInt8) (rows : List StackRow)
    (temp : List (Word × Nat)) (g : Nat → Word) (back o : Word) (m0 : Memory) : Prop :=
  ∀ (w : State) (out' : Word) (cap' : Nat), w.pc = coreAMD64StackMoveBase + 90 → w.fsBase = fs →
    w.regs 4 = E.sp + 18446744073709551520#64 → w.directionFlag = false →
    Slots w.mem E.sp (moveSaved g E.guard back) → readLE w.mem (E.sp + o) 8 = 0 →
    UpperKept E (o, 24) m0 w.mem →
    Stage H S base start E mine k w.mem n old room last out' cap' rows temp → Served p lib post w

/-- The saved words lie below the stack pointer. -/
private theorem saved_low (g : Nat → Word) (a b : Word) : ∀ v ∈ moveSaved g a b,
    Lower (v.1, 8) ∧ (v.1 + 65760#64).toNat + 8 ≤ 67616 := by
  simp only [moveSaved, List.forall_mem_cons]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    List.forall_mem_nil _⟩

/-- There is room for one more header. -/
private theorem Stage.moveFit (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks a c ++ temp)) (v : ByteVector u.mem (E.sp + o) a c bytes)
    (place : Upper (o, 24)) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (short : bytes.length ≤ 520)
    (some : rows.length < cap) (pc : u.pc = coreAMD64StackMoveBase + 49) (tls : u.fsBase = fs)
    (top : u.regs 4 = E.sp + 18446744073709551520#64) (df : u.directionFlag = false)
    (three : u.regs 3 = nextPlace out rows) (five : u.regs 5 = E.sp + o) (seven : u.regs 7 = E.vec)
    (saved : Slots u.mem E.sp (moveSaved g E.guard back)) (same : UpperKept E (o, 24) m u.mem)
    (done : MoveDone p H lib post S base start fs E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have srcIn : ISA.Part (E.sp + o, 24) S := fixed.frame.slot o 24 place.fit
  have srcVec : Apart (E.sp + o, 24) (E.vec, 24) := fixed.apart.mono (E.slot o 24 place.fit)
  obtain ⟨write, -, vecGap, -, writeVec⟩ := push_places fixed h some
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  obtain ⟨own, part, -⟩ := nextPlace_inside h some
  obtain ⟨pcU, r, f, m1, fsU⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pc, tls, top2, keep, h0, h8, h16, end_, zero⟩ := moveStore (f := f)
    (fs := fsU) (numeric.mover fixed h) room' three five seven writeVec write
    (span_part fixed.ses.read srcIn (by decide : 24 < 2 ^ 47))
    (span_part fixed.ses.write srcIn (by decide : 24 < 2 ^ 47)) vecGap (outer.mono_right srcIn)
    srcVec v.first v.last v.stop
  replace keep : Changes (pushRanges E out rows [(o, 24)]) m1 w.mem := keep
  have owned : ∀ r ∈ pushRanges E out rows [(o, 24)], H.Owned m1 r.1 r.2 :=
    List.forall_mem_cons.mpr ⟨h.work.owned (r := (nextPlace out rows, 24))
        ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ own), part⟩,
      List.forall_mem_cons.mpr ⟨h.work.owned (r := (E.vec + 8#64, 8)) ⟨S, List.mem_cons_self,
          (vecEnd E).trans fixed.inside⟩,
        List.forall_mem_singleton.mpr (h.work.owned (r := (E.sp + o, 24))
          ⟨S, List.mem_cons_self, srcIn⟩)⟩⟩
  have kept : H.Keeps (pushRanges E out rows [(o, 24)]) m1 w.mem := .changes keep owned
  have each : ∀ r ∈ pushRanges E out rows [(o, 24)], Apart r S ∨ Part r (E.vec, 24) ∨
      ∃ q, r = (E.sp + q.1, q.2) ∧ q = (o, 24) :=
    List.forall_mem_cons.mpr ⟨.inl outer, List.forall_mem_cons.mpr ⟨.inr (.inl (vecEnd E)),
      List.forall_mem_singleton.mpr (.inr (.inr ⟨_, rfl, rfl⟩))⟩⟩
  have blocks : ∀ b ∈ scriptBlocks a c, b ∈ scriptBlocks a c ++ temp := fun b mem =>
    List.mem_append_left _ mem
  have data := h.tempData blocks v.fits v.small kept (List.forall_mem_cons.mpr
    ⟨fun b mem => others b (by simp [mem]), List.forall_mem_cons.mpr
      ⟨fun b mem => ((h.tempAway (blocks b mem)).mono_right ((vecEnd E).trans fixed.inside)).symm,
        List.forall_mem_singleton.mpr fun b mem =>
          ((h.tempAway (blocks b mem)).mono_right srcIn).symm⟩⟩) v.data
  have stage := Stage.push (row := ⟨a, c, bytes⟩) (os := [(o, 24)]) fixed h some keep
    (List.forall_mem_singleton.mpr fun z mem => free z (List.mem_cons_of_mem _ mem))
    (List.forall_mem_singleton.mpr place.fit)
    (h.skipKept fixed some keep (List.forall_mem_singleton.mpr (free _ List.mem_cons_self)))
    ⟨h0, h8, h16, v.fits, v.small, v.null, data⟩ (end_.trans ?_) short
  · exact .code path (done w _ _ pc tls (top2.trans top) (path.direction.trans df)
      (h.savedKept fixed saved kept place (saved_low _ _ _) fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩)) zero
      (same.trans (h.upperKept fixed kept fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))) stage)
  · rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24)

/-- The slots that change while the stack grows. -/
private def growLower : List (Word × Nat) :=
  [(18446744073709551528#64, 8), (18446744073709551512#64, 8), lowSlot 18446744073709551520#64]

/-- They are below the stack pointer and hold no saved word. -/
private theorem growLower_free (g : Nat → Word) (x y : Word) : ∀ q ∈ growLower, Lower q ∧
    ∀ v ∈ moveSaved g x y, SlotsApart q (v.1, 8) := by
  intro q mem
  refine ⟨(by decide : ∀ q ∈ growLower, Lower q) q mem, ?_⟩
  simp only [moveSaved, List.forall_mem_cons]
  revert q
  decide

/-- The old outer block is released, and the stack gets the larger one. -/
private theorem Stage.moveSwap {array : Word} {two : Memory} (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k two n old room last out cap rows
      ((array, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)))
    (headers : RowsAt two array (rows ++ [⟨a, c, bytes⟩])) (place : Upper (o, 24))
    (short : bytes.length ≤ 520) (full : rows.length = cap) (few : rows.length ≤ 4000256)
    (nonnull : array ≠ 0) (df : u.directionFlag = false)
    (saved : Slots two E.sp (moveSaved g E.guard back)) (zero : readLE two (E.sp + o) 8 = 0)
    (same : UpperKept E (o, 24) m two)
    (rest : if rows.length = 0 then u.pc = coreAMD64StackMoveBase + 317 ∧ u.fsBase = fs ∧
        u.mem = two ∧ Rehousing E.sp E.vec out (E.sp + o) array rows.length u.regs ∧
        u.regs 0 = array + word 24
      else ∃ q heap, Calling (E.sp + 18446744073709551520#64) fs q heap (HeapService.delete).base
          (coreAMD64StackMoveBase + 338) u ∧ u.regs 7 = out ∧ u.regs 6 = word (24 * rows.length) ∧
        (q 12 = E.vec ∧ q 14 = array ∧ q 15 = array + word (24 * grown rows.length)) ∧
        readLE u.mem (E.sp + 18446744073709551528#64) 8 = array + word (24 * (rows.length + 1)) ∧
        Changes (spots E.sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) two u.mem)
    (done : MoveDone p H lib post S base start fs E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have free' := growLower_free g E.guard back
  have big : rows.length < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  have null : rows.length = 0 ↔ out = 0 := by rw [full]; exact h.stack.null
  -- the final step from the memory `two`
  have finish (w : State) (keep : H.Keeps ((E.vec, 24) :: (scriptBlocks out (24 * cap) ++
      spots E.sp growLower)) two w.mem) (work : HeapWork H S base w.mem (stackBlocks array
        (grown rows.length) (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++
          (temp ++ mine))) k)
      (first : readLE w.mem E.vec 8 = array)
      (end_ : readLE w.mem (E.vec + 8#64) 8 = array + word (24 * (rows.length + 1)))
      (stop : readLE w.mem (E.vec + 16#64) 8 = array + word (24 * grown rows.length))
      (pc : w.pc = coreAMD64StackMoveBase + 90) (tls : w.fsBase = fs)
      (top : w.regs 4 = E.sp + 18446744073709551520#64) (df : w.directionFlag = false) :
      Served p lib post w := by
    have each : ∀ r ∈ (E.vec, 24) :: (scriptBlocks out (24 * cap) ++ spots E.sp growLower),
        Apart r S ∨ Part r (E.vec, 24) ∨ ∃ q, r = (E.sp + q.1, q.2) ∧ q ∈ growLower := by
      refine List.forall_mem_cons.mpr ⟨.inr (.inl .refl), fun r mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl (h.work.away r (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ mem)))))
      · obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
        exact .inr (.inr ⟨q, rfl, own⟩)
    refine done w array _ pc tls top df
      (h.savedKept fixed saved keep place (saved_low _ _ _) fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, own⟩ => ⟨q, eq, .inr (free' q own).2⟩))
      ?_ (same.trans (h.upperKept fixed keep fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, own⟩ => ⟨q, eq, .inr (free' q own).1⟩)))
      (h.rehoused fixed headers big.1 big.2 nonnull short keep (by decide) (by decide) work first
        end_ stop)
    have up : Upper (o, 8) := by unfold Upper at place ⊢; dsimp only at *; omega
    exact (h.slotRead (z := (o, 8)) fixed keep up.fit fun r mem =>
      (each r mem).imp_right (Or.imp_right fun ⟨q, eq, own⟩ =>
        ⟨q, eq, up.apart (free' q own).1⟩)).trans zero
  have order : (stageBlocks old room out cap rows ((array, 24 * grown rows.length) ::
      (scriptBlocks a c ++ temp)) ++ mine).Perm (scriptBlocks out (24 * cap) ++ (stackBlocks array
        (grown rows.length) (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++
          (temp ++ mine)))) := by
    refine List.perm_iff_count.mpr fun x => ?_
    simp only [stageBlocks, stackBlocks, rowBlocks_snoc, StackRow.blocks, List.count_append,
      List.count_cons, blocks_some (show 24 * grown rows.length ≠ 0 by omega), List.count_nil]
    omega
  have vecOwn {j : Nat} {blocks : List (Word × Nat)} :
      ∀ r ∈ [(E.vec, 24)], ∃ q ∈ S :: blocks, Part r q ∧ j = j :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.inside, rfl⟩
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcU, r, f, m1, fsU⟩ := u
    obtain ⟨pc, tls, mem, held, last'⟩ := rest
    dsimp only at *
    subst pc tls mem
    rw [none] at held
    obtain ⟨-, w, path, pc, tls, top, keep, first, end_, stop⟩ := moveNone (f := f) (fs := fsU)
      (numeric.mover fixed h) room' held (null.mp none) last' writeVec
    have empty : scriptBlocks out (24 * cap) = [] := by simp [scriptBlocks, ← full, none]
    refine .code path (finish w ?_ ?_ first (by rw [none]; exact end_) (by rw [none]; exact stop) pc
      tls (top.trans held.1) (path.direction.trans df))
    · exact (Heap.Keeps.changes keep (List.forall_mem_singleton.mpr
        (h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩))).mono (by simp)
    · have work := h.work.perm order
      rw [empty, List.nil_append] at work
      exact work.changes keep (List.forall_mem_singleton.mpr
        ⟨S, List.mem_cons_self, fixed.inside⟩)
  rw [ite_eq_right none] at rest
  obtain ⟨q, heap, call, block, count, ⟨q12, q14, q15⟩, spill, keepL⟩ := rest
  have inner : Inner 18446744073709551520#64 := by decide
  have stageL := h.changes fixed keepL (by decide) (by decide)
  have workL := stageL.work.perm order
  rw [blocks_some (by omega), List.singleton_append] at workL
  obtain ⟨news, trail, own⟩ := stageL.trail
  refine destroyBlock fixed.ses (inner.frame fixed.frame) (by decide) (by decide) call df
    (by decide) workL (by omega) trail ⟨E.range, List.mem_cons_self, by
      rw [low_range]
      exact E.slots inner.fit _ (List.mem_map.mpr ⟨_, List.mem_singleton_self _, rfl⟩)⟩
    ⟨_, List.mem_append_right _ (own (out, 24 * cap) ?_), .refl⟩ block (full ▸ count)
    fun w site keepW work' _ => ?_
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [blocks_some (by omega)]
    exact List.mem_singleton_self _
  have range : [callRange (E.sp + 18446744073709551520#64)] =
      spots E.sp [lowSlot 18446744073709551520#64] := by rw [low_range]; rfl
  replace keepW : H.Keeps ((out, 24 * cap) :: spots E.sp [lowSlot 18446744073709551520#64]) u.mem
      w.mem := range ▸ keepW
  have outAway : Apart (out, 24 * cap) S := workL.away _ List.mem_cons_self
  have spillW := (stageL.slotRead (z := (18446744073709551528#64, 8)) fixed keepW (by decide)
    (List.forall_mem_cons.mpr ⟨.inl outAway, beside_spots (by decide)⟩)).trans spill
  obtain ⟨pcW, r, f, m1, fsW⟩ := w
  obtain ⟨pc, top, held, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp held
  obtain ⟨-, v, path, pc, tls, topV, keepV, first, end_, stop⟩ := moveReplaced (f := f) (fs := fsW)
    ⟨(numeric.work fixed.ses work').2.1, numeric.moveRun⟩ room' top (regs.2.2.1.trans q12)
    (regs.2.2.2.2.1.trans q14) (regs.2.2.2.2.2.trans q15) spillW writeVec
  have vecIn : ∀ r ∈ [(E.vec, 24)], ∃ q ∈ S :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++ (temp ++ mine))), Part r q :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.inside⟩
  refine .code path (finish v ?_ (work'.changes keepV vecIn) first end_ stop pc tls (topV.trans top)
    (path.direction.trans df))
  have k1 : H.Keeps (spots E.sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) two
      u.mem := .changes keepL (fixed.frame.owned h.work (by decide))
  have k3 : H.Keeps [(E.vec, 24)] m1 v.mem := .changes keepV fun r mem =>
    work'.owned (vecIn r mem)
  rw [blocks_some (by omega)]
  exact ((k1.mono (by simp [spots, growLower])).trans
    (keepW.mono (by simp [spots, growLower]))).trans (k3.mono (by simp))

/-- The outer block is full. -/
private theorem Stage.moveGrow (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + units (24 * grown rows.length)) u.mem n old room last out
      cap rows (scriptBlocks a c ++ temp)) (v : ByteVector u.mem (E.sp + o) a c bytes)
    (place : Upper (o, 24)) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (short : bytes.length ≤ 520)
    (full : rows.length = cap) (few : rows.length ≤ 4000256)
    (pc : u.pc = coreAMD64StackMoveBase + 128) (tls : u.fsBase = fs)
    (top : u.regs 4 = E.sp + 18446744073709551520#64) (df : u.directionFlag = false)
    (three : u.regs 3 = nextPlace out rows) (five : u.regs 5 = E.sp + o) (seven : u.regs 7 = E.vec)
    (twelve : u.regs 12 = E.vec) (saved : Slots u.mem E.sp (moveSaved g E.guard back))
    (same : UpperKept E (o, 24) m u.mem)
    (done : MoveDone p H lib post S base start fs E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have srcIn : ISA.Part (E.sp + o, 24) S := fixed.frame.slot o 24 place.fit
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have readSrc : UserSpan p.readable (E.sp + o) 24 :=
    span_part fixed.ses.read srcIn (by decide : 24 < 2 ^ 47)
  have writeSrc : UserSpan p.writable (E.sp + o) 24 :=
    span_part fixed.ses.write srcIn (by decide : 24 < 2 ^ 47)
  have free' := growLower_free g E.guard back
  have lowers {os : List (Word × Nat)} (sub : ∀ q ∈ os, q ∈ growLower) :
      ∀ r ∈ spots E.sp os, ∃ q, r = (E.sp + q.1, q.2) ∧ q ∈ growLower := by
    intro r mem
    obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨q, rfl, sub q own⟩
  -- the request
  obtain ⟨pcU, r, f, m1, fsU⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, q, call, count, ⟨q3, q5, q12, q13, q15⟩, spill, keep⟩ := moveRequest
    (f := f) (fs := fsU) (numeric.mover fixed h) room' top three five seven twelve readVec
    h.stack.first few
  have kept : H.Keeps (spots E.sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) m1
      t.mem := .changes keep (fixed.frame.owned h.work (by decide))
  have stage1 := h.changes fixed keep (by decide) (by decide)
  have blocks : ∀ b ∈ scriptBlocks a c, b ∈ scriptBlocks a c ++ temp := fun b mem =>
    List.mem_append_left _ mem
  have v1 := h.vectorSlots fixed v place.fit blocks kept (fun z mem =>
    place.apart ((by decide : ∀ z ∈ [((18446744073709551528#64 : Word), 8),
      (18446744073709551512#64, 8)], Lower z) z mem)) (by decide)
  have saved1 := h.savedKept fixed saved kept place (saved_low _ _ _) fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by decide) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).2⟩)
  have same1 := same.trans (h.upperKept fixed kept fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by decide) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).1⟩))
  have pos : 0 < 24 * grown rows.length := by unfold grown; omega
  refine .code path (stage1.createInLarge (d := 18446744073709551520#64) (by decide) fixed call
    (path.direction.trans df) (by decide) count pos (by unfold grown largeLimit; omega)
    fun w site nonnull keepW stage2 => ?_)
  have v2 := stage1.vectorSlots fixed v1 place.fit blocks keepW (fun z mem =>
    place.apart ((by decide : ∀ z ∈ [lowSlot 18446744073709551520#64], Lower z) z mem)) (by decide)
  have saved2 := stage1.savedKept fixed saved1 keepW place (saved_low _ _ _) fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by simp [growLower]) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).2⟩)
  have same2 := same1.trans (stage1.upperKept fixed keepW fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by simp [growLower]) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).1⟩))
  have spill2 := (stage1.slotRead (z := (18446744073709551528#64, 8)) fixed keepW (by decide)
    (beside_spots (by decide))).trans spill
  have full' : rows.length = cap := full
  have size : 24 * rows.length ≤ 24 * grown rows.length := by unfold grown; omega
  have own : (w.regs 0, 24 * grown rows.length) ∈
      (w.regs 0, 24 * grown rows.length) :: (scriptBlocks a c ++ temp) := List.mem_cons_self
  have listed : (w.regs 0, 24 * grown rows.length) ∈ stageBlocks old room out cap rows
      ((w.regs 0, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)) ++ mine :=
    List.mem_append_left _ (by simp [stageBlocks])
  have place' := place_inside (array := w.regs 0) _ few
  have writes (r : Word × Nat) (part : ISA.Part r (w.regs 0, 24 * grown rows.length))
      (le : r.2 < 2 ^ 47) : UserSpan p.writable r.1 r.2 :=
    fixed.ses.writable stage2.work ⟨_, List.mem_cons_of_mem _ listed, part⟩ le
  have null : rows.length = 0 ↔ out = 0 := by rw [full']; exact h.stack.null
  have outBlock (some : rows.length ≠ 0) : (out, 24 * rows.length) ∈ stageBlocks old room out cap
      rows ((w.regs 0, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)) ++ mine := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    rw [← full', blocks_some (by omega)]
    exact List.mem_singleton_self _
  have outRead : UserSpan p.readable out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none, null.mp none]
      exact ⟨by decide, fun i lt => by omega⟩
    · exact fixed.ses.readable stage2.work (r := (_, _))
        ⟨_, List.mem_cons_of_mem _ (outBlock none), .refl⟩ (by dsimp only; omega)
  have apart : DisjointRead (w.regs 0) (24 * rows.length) out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none]
      exact fun i lt => by omega
    · have pairs := (List.pairwise_append.mp (List.pairwise_append.mp stage2.work.apart).1).2.1
      have cross := (List.pairwise_append.mp pairs).2.2 (out, 24 * rows.length) (by
        refine List.mem_append_left _ ?_
        rw [← full', blocks_some (by omega)]
        exact List.mem_singleton_self _) _ own
      exact (cross.symm.mono (Part.head size)).reads
  obtain ⟨pcW, r2, f2, m2, fsW⟩ := w
  obtain ⟨pcE, top2, kept2, tls2, df2⟩ := site
  dsimp only at *
  subst pcE tls2
  have saved_all := calleeSaved_all.mp kept2
  obtain ⟨-, t3, path3, one, two, keepOne, h0, h8, h16, zero, moved, rest⟩ := moveHeaders (f := f2)
    (fs := fsW) (numeric.mover fixed stage2) room' top2 (saved_all.1.trans q3)
    (saved_all.2.1.trans q5) (saved_all.2.2.1.trans q12) (saved_all.2.2.2.1.trans q13)
    (saved_all.2.2.2.2.2.trans q15) rfl spill2 readVec (by rw [stage2.stack.stop, full'])
    (writes _ place' (by decide : 24 < 2 ^ 47)) readSrc writeSrc
    (((stage2.tempAway own).mono place').mono_right srcIn) v2.first v2.last v2.stop few
    (writes _ (Part.head size) (by dsimp only; omega)) outRead apart null
  refine .code path3 ?_
  -- the new header
  have wide : Changes ((r2 0, 24 * grown rows.length) :: spots E.sp [(o, 24)]) m2 one :=
    keepOne.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, place'⟩,
      List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .refl⟩⟩)
  have stageOne := stage2.fill (os := [(o, 24)]) fixed wide (List.forall_mem_singleton.mpr free)
    (List.forall_mem_singleton.mpr place.fit)
  have keepH : H.Keeps ((r2 0, 24 * grown rows.length) :: spots E.sp [(o, 24)]) m2 one :=
    .changes wide (List.forall_mem_cons.mpr
      ⟨stage2.work.owned ⟨_, List.mem_cons_of_mem _ listed, .refl⟩,
        List.forall_mem_singleton.mpr (stage2.work.owned ⟨S, List.mem_cons_self, srcIn⟩)⟩)
  have away2 : Apart (r2 0, 24 * grown rows.length) S := stage2.tempAway own
  have each : ∀ r ∈ (r2 0, 24 * grown rows.length) :: spots E.sp [(o, 24)], Apart r S ∨
      Part r (E.vec, 24) ∨ ∃ q, r = (E.sp + q.1, q.2) ∧ q = (o, 24) :=
    List.forall_mem_cons.mpr ⟨.inl away2, List.forall_mem_singleton.mpr
      (.inr (.inr ⟨_, rfl, rfl⟩))⟩
  have others : ∀ b ∈ scriptBlocks a c, Apart (r2 0, 24 * grown rows.length) b := by
    intro b mem
    have pairs := (List.pairwise_append.mp stage2.work.apart).1
    have tail := (List.pairwise_append.mp (List.pairwise_append.mp pairs).2.1).2.1
    exact (List.pairwise_cons.mp tail).1 b (List.mem_append_left _ mem)
  have data := stage2.tempData (a := a) (c := c)
    (fun b mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) v2.fits v2.small keepH
    (List.forall_mem_cons.mpr ⟨others, List.forall_mem_singleton.mpr fun b mem =>
      ((stage2.tempAway (List.mem_cons_of_mem _ (List.mem_append_left _ mem))).mono_right
        srcIn).symm⟩) v2.data
  obtain ⟨keepT, headers, stageTwo⟩ := stageOne.headersMoved fixed (by unfold grown; omega)
    (by unfold grown; omega) moved h0 h8 h16 data v2.fits v2.small v2.null
  have keepT' : H.Keeps [(r2 0, 24 * grown rows.length)] one two := .changes keepT
    (List.forall_mem_singleton.mpr (stageOne.work.owned
      ⟨_, List.mem_cons_of_mem _ listed, .refl⟩))
  have keepAll := keepH.trans (keepT'.mono (by simp))
  exact stageTwo.moveSwap numeric fixed headers place short full' few nonnull
    (path3.direction.trans df2)
    (stage2.savedKept fixed saved2 keepAll place (saved_low _ _ _) fun r mem =>
      (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))
    ((stageOne.slotRead (z := (o, 8)) fixed keepT' (by unfold Upper at place; bv_omega)
      (List.forall_mem_singleton.mpr (.inl away2))).trans zero)
    (same2.trans (stage2.upperKept fixed keepAll fun r mem =>
      (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))) rest done

/-- A handler moves a vector of its frame onto the stack. -/
theorem Stage.moveCall (numeric : Numeric p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + growth rows.length cap) u.mem n old room last out cap rows
      (scriptBlocks a c ++ temp))
    (v : ByteVector u.mem (E.sp + o) a c bytes) (place : Upper (o, 24))
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (call : Calling E.sp fs g m coreAMD64StackMoveBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = E.vec) (from_ : u.regs 6 = E.sp + o)
    (few : rows.length ≤ 4000256) (short : bytes.length ≤ 520)
    (next : ∀ w out' cap', CallSite E.sp fs g back w → readLE w.mem (E.sp + o) 8 = 0 →
      UpperKept E (o, 24) u.mem w.mem →
      Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [⟨a, c, bytes⟩]) temp →
      Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have srcIn : ISA.Part (E.sp + o, 24) S := fixed.frame.slot o 24 place.fit
  have readSrc : UserSpan p.readable (E.sp + o) 24 :=
    span_part fixed.ses.read srcIn (by decide : 24 < 2 ^ 47)
  have writeSrc : UserSpan p.writable (E.sp + o) 24 :=
    span_part fixed.ses.write srcIn (by decide : 24 < 2 ^ 47)
  have srcVec : Apart (E.sp + o, 24) (E.vec, 24) := fixed.apart.mono (E.slot o 24 place.fit)
  have canary {j : Nat} {blocks : List (Word × Nat)} {heap : Memory}
      (work : HeapWork H S base heap blocks j) : readLE heap (fs + 40#64) 8 = E.guard :=
    (fixed.ses.canary work).trans fixed.guard
  -- the epilogue
  have leave : MoveDone p H lib post S base start fs E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o u.mem := by
    intro w out' cap' pc tls top df saved zero same stage
    obtain ⟨pcW, r, f, m0, fsW⟩ := w
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, pc, top, kept, tls, mem⟩ := moveLeave (f := f) (r := r)
      (numeric.mover fixed stage) room' top user (canary stage.work) fixed.ses.tls saved
    exact .code path (next t out' cap' ⟨pc, top, kept, tls, path.direction.trans df⟩ (mem ▸ zero)
      (mem ▸ same) (mem ▸ stage))
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, t, path, pc, tls, top1, three, five, six, seven, twelve, keep, saved⟩ := moveEnter
    (f := f) (guard := E.guard) (numeric.mover fixed h) room' top linkAt (canary h.work)
    fixed.ses.tls (fixed.frame.guard fixed.ses) at_ from_ readVec h.stack.last h.stack.stop
    fixed.apart
  have savedG : Slots t.mem E.sp (moveSaved g E.guard back) := by
    have kept' := calleeSaved_all.mp kept
    simp only [moveSaved, ← kept'.1, ← kept'.2.1, ← kept'.2.2.1, ← kept'.2.2.2.1, ← kept'.2.2.2.2.1,
      ← kept'.2.2.2.2.2]
    exact saved
  have stage1 := h.changes fixed keep (by decide) (by decide)
  have blocks : ∀ b ∈ scriptBlocks a c, b ∈ scriptBlocks a c ++ temp := fun b mem =>
    List.mem_append_left _ mem
  have keep1 : H.Keeps (spots E.sp moveSlots) m0 t.mem :=
    .changes keep (fixed.frame.owned h.work (by decide))
  have v1 := h.vectorSlots fixed v place.fit blocks keep1 (fun z mem =>
    place.apart ((by decide : ∀ z ∈ moveSlots, Lower z) z mem)) (by decide)
  have same1 : UpperKept E (o, 24) m0 t.mem := h.upperKept fixed keep1 fun r mem => by
    obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
    exact .inr (.inr ⟨q, rfl, .inr ((by decide : ∀ z ∈ moveSlots, Lower z) q own)⟩)
  have df1 := path.direction.trans df
  refine .code path ?_
  obtain ⟨pc1, r1, f1, m1, fs1⟩ := t
  dsimp only at *
  subst tls
  have fits := h.stack.fits
  by_cases some : rows.length < cap
  · -- there is room for one more header
    have ne : ¬out + word (24 * rows.length) = out + word (24 * cap) := nextPlace_ne h some
    rw [ite_eq_right ne] at pc
    exact stage1.fewer.moveFit numeric fixed v1 place free short some pc rfl top1 df1
      three five seven savedG same1 leave
  -- the outer block is full
  have full : rows.length = cap := by omega
  rw [ite_eq_left (by rw [full])] at pc
  rw [growth_full full.ge] at stage1
  exact stage1.moveGrow numeric fixed v1 place free short full few pc rfl top1 df1 three five seven
    twelve savedG same1 leave

end BtcLean.Impl.ISA.X86.Interpreter

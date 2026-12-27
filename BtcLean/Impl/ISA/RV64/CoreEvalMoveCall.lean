import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalCallSlots
import BtcLean.Impl.ISA.RV64.CoreEvalInner
import BtcLean.Impl.ISA.RV64.CoreEvalMoveGrowCode
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # A handler moves its result onto the script stack on RV64

  The result is a byte vector whose header is a slot of the frame. The
  called function takes over its block, so it needs no copy of the contents.
  Only a full stack needs one request for a larger outer block.

  Checked claims:
  * After the call the stack has one more element with the contents of the
    vector, and the vector in the frame is empty.
  * The other slots of the frame keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out back a o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- What the function has to establish before its epilogue. -/
def MoveDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (cell : Word) (E : EvalCall) (mine : List (Word × Nat))
    (k n : Nat) (old : Word) (room : Nat) (last : List UInt8) (rows : List StackRow)
    (temp : List (Word × Nat)) (g : Nat → Word) (back o : Word) (m0 : Memory) : Prop :=
  ∀ (w : State) (out' : Word) (cap' : Nat), w.pc = coreRV64StackMoveBase + 76 →
    Regs (moverLive g E.sp E.vec cell) w.regs →
    Slots w.mem E.sp (moverSaved g (readLE base cell 8) back) → readLE w.mem (E.sp + o) 8 = 0 →
    BodyKept E (o, 24) m0 w.mem →
    Stage H S base start E mine k w.mem n old room last out' cap' rows temp → Served p lib post w

/-- The saved words lie below the stack pointer. -/
private theorem saved_low (g : Nat → Word) (a b : Word) : ∀ v ∈ moverSaved g a b,
    Beneath (v.1, 8) ∧ (v.1 + 65776#64).toNat + 8 ≤ 67520 := by
  simp only [moverSaved, List.forall_mem_cons]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, List.forall_mem_nil _⟩

/-- A slot of the frame at a multiple of eight. -/
private theorem slot_even (fixed : EvalFixed p H lib S base start cell E)
    (level : o.toNat % 8 = 0) : (E.sp + o).toNat % 8 = 0 := by
  have := fixed.frame.aligned
  rw [BitVec.toNat_add]
  omega

/-- There is room for one more header. -/
private theorem Stage.moveFit (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks a c ++ temp)) (v : ByteVector u.mem (E.sp + o) a c bytes)
    (place : InBody (o, 24)) (level : o.toNat % 8 = 0)
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z) (short : bytes.length ≤ 520)
    (some : rows.length < cap) (pc : u.pc = coreRV64StackMoveBase + 48)
    (live : Regs (moverLive g E.sp E.vec cell) u.regs) (r8 : u.regs 8 = nextPlace out rows)
    (r11 : u.regs 11 = E.sp + o) (r10 : u.regs 10 = E.vec)
    (saves : Slots u.mem E.sp (moverSaved g (readLE base cell 8) back))
    (same : BodyKept E (o, 24) m u.mem)
    (done : MoveDone p H lib post S base start cell E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have srcIn : Part (E.sp + o, 24) S := fixed.frame.slot o 24 place.fit
  have srcVec : Apart (E.sp + o, 24) (E.vec, 24) := fixed.apart.mono (E.slot o 24 place.fit)
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  obtain ⟨own, part, -⟩ := nextPlace_inside h some
  have write : Span p.writable (nextPlace out rows) 24 := fixed.ses.writable h.work
    (r := (nextPlace out rows, 24)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ own), part⟩
  obtain ⟨pcU, r, m1⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨w, path, pc, live2, keep, h0, h8, h16, end_, zero⟩ := moverStore
    (numeric.mover fixed.ses h.work) r8 r11 r10 live
    (span_part fixed.ses.write fixed.inside fixed.ses.gap) write
    (span_part fixed.ses.read srcIn ⟨_, fixed.ses.last⟩)
    (span_part fixed.ses.write srcIn fixed.ses.gap) fixed.vecEven (place_even h.even rows)
    (slot_even fixed level) (outer.mono_right fixed.inside) (outer.mono_right srcIn)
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
    (List.forall_mem_singleton.mpr free) (List.forall_mem_singleton.mpr place.fit)
    ⟨h0, h8, h16, v.fits, v.small, v.null, data⟩ (end_.trans ?_) short
  · exact .code path (done w _ _ pc live2
      (h.savedKept fixed saves kept place (saved_low _ _ _) fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩)) zero
      (same.trans (h.bodyKept fixed kept fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))) stage)
  · rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24)

/-- The slot that changes while the stack grows. -/
private def growLower : List (Word × Nat) :=
  [(18446744073709551512#64, 8), lowSlot 18446744073709551504#64]

/-- They are below the stack pointer and hold no saved word. -/
private theorem growLower_free (g : Nat → Word) (x y : Word) : ∀ q ∈ growLower, Beneath q ∧
    ∀ v ∈ moverSaved g x y, SlotsApart q (v.1, 8) := by
  intro q mem
  refine ⟨(by decide : ∀ q ∈ growLower, Beneath q) q mem, ?_⟩
  simp only [moverSaved, List.forall_mem_cons]
  revert q
  decide

/-- The old outer block is released, and the stack gets the larger one. -/
private theorem Stage.moveSwap {array : Word} {two : Memory} (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k two n old room last out cap rows
      ((array, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)))
    (headers : RowsAt two array (rows ++ [⟨a, c, bytes⟩])) (place : InBody (o, 24))
    (short : bytes.length ≤ 520) (full : rows.length = cap) (few : rows.length ≤ 4000000)
    (nonnull : array ≠ 0) (evenA : array.toNat % 8 = 0)
    (saves : Slots two E.sp (moverSaved g (readLE base cell 8) back))
    (zero : readLE two (E.sp + o) 8 = 0) (same : BodyKept E (o, 24) m two)
    (rest : if rows.length = 0 then u.pc = coreRV64StackMoveBase + 282 ∧ u.mem = two ∧
        Regs (relocateLive g E.sp E.vec cell out array rows.length) u.regs ∧
        u.regs 20 = array + word (24 * (rows.length + 1))
      else ∃ q, Calling (E.sp + 18446744073709551504#64) q two (HeapService.delete).base
          (coreRV64StackMoveBase + 282) u ∧ u.regs 10 = out ∧ u.regs 11 = word (24 * rows.length) ∧
        Regs (relocateLive g E.sp E.vec cell out array rows.length) q ∧
        q 20 = array + word (24 * (rows.length + 1)))
    (done : MoveDone p H lib post S base start cell E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have writeVec : Span p.writable E.vec 24 := span_part fixed.ses.write fixed.inside fixed.ses.gap
  have free' := growLower_free g (readLE base cell 8) back
  have big : rows.length < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  -- the final step from the memory `two`
  have finish (w : State) (keep : H.Keeps ((E.vec, 24) :: (scriptBlocks out (24 * cap) ++
      spots E.sp growLower)) two w.mem) (work : HeapWork H S base w.mem (stackBlocks array
        (grown rows.length) (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++
          (temp ++ mine))) k)
      (first : readLE w.mem E.vec 8 = array)
      (end_ : readLE w.mem (E.vec + 8#64) 8 = array + word (24 * (rows.length + 1)))
      (stop : readLE w.mem (E.vec + 16#64) 8 = array + word (24 * grown rows.length))
      (pc : w.pc = coreRV64StackMoveBase + 76)
      (live : Regs (moverLive g E.sp E.vec cell) w.regs) : Served p lib post w := by
    have each : ∀ r ∈ (E.vec, 24) :: (scriptBlocks out (24 * cap) ++ spots E.sp growLower),
        Apart r S ∨ Part r (E.vec, 24) ∨ ∃ q, r = (E.sp + q.1, q.2) ∧ q ∈ growLower := by
      refine List.forall_mem_cons.mpr ⟨.inr (.inl .refl), fun r mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl (h.work.away r (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ mem)))))
      · obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
        exact .inr (.inr ⟨q, rfl, own⟩)
    refine done w array _ pc live
      (h.savedKept fixed saves keep place (saved_low _ _ _) fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, own⟩ => ⟨q, eq, .inr (free' q own).2⟩))
      ?_ (same.trans (h.bodyKept fixed keep fun r mem =>
        (each r mem).imp_right (Or.imp_right fun ⟨q, eq, own⟩ => ⟨q, eq, .inr (free' q own).1⟩)))
      (h.rehoused fixed headers big.1 big.2 evenA nonnull short keep (by decide) (by decide) work
        first end_ stop)
    have up : InBody (o, 8) := by unfold InBody at place ⊢; dsimp only at *; omega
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
  by_cases none : rows.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcU, r, m1⟩ := u
    obtain ⟨pc, mem, held, last'⟩ := rest
    dsimp only at *
    subst pc mem
    obtain ⟨w, path, pc, regs, keep, first, end_, stop⟩ := moverInstall
      (numeric.mover fixed.ses h.work) (relocate_all held).2.2.2.2.1
      (relocate_all held).2.2.2.2.2.2.2.2.2.2.2.2.1 (relocate_all held).2.2.2.2.2.2.2.2.2.2.2.2.2
      last' writeVec fixed.vecEven
    have empty : scriptBlocks out (24 * cap) = [] := by simp [scriptBlocks, ← full, none]
    refine .code path (finish w ?_ ?_ first end_ stop pc (regs ▸ relocate_live held))
    · exact (Heap.Keeps.changes keep (List.forall_mem_singleton.mpr
        (h.work.owned (r := (E.vec, 24)) ⟨S, List.mem_cons_self, fixed.inside⟩))).mono (by simp)
    · have work := h.work.perm order
      rw [empty, List.nil_append] at work
      exact work.changes keep (List.forall_mem_singleton.mpr
        ⟨S, List.mem_cons_self, fixed.inside⟩)
  rw [ite_eq_right none] at rest
  obtain ⟨q, call, block, count, held, q20⟩ := rest
  have inner : Inner 18446744073709551504#64 := by decide
  have mem := call.mem
  subst mem
  have workL := h.work.perm order
  rw [blocks_some (by omega), List.singleton_append] at workL
  obtain ⟨news, trail, own⟩ := h.trail
  refine destroyBlock fixed.ses (inner.frame fixed.frame) (by decide) call (by decide)
    workL (by omega) trail ⟨E.range, List.mem_cons_self, by
      rw [low_range]
      exact E.slots inner.fit _ (List.mem_map.mpr ⟨_, List.mem_singleton_self _, rfl⟩)⟩
    ⟨_, List.mem_append_right _ (own (out, 24 * cap) ?_), .refl⟩ block (full ▸ count)
    fun w site keepW work' _ => ?_
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [blocks_some (by omega)]
    exact List.mem_singleton_self _
  have range : [callRange (E.sp + 18446744073709551504#64)] =
      spots E.sp [lowSlot 18446744073709551504#64] := by rw [low_range]; rfl
  replace keepW : H.Keeps ((out, 24 * cap) :: spots E.sp [lowSlot 18446744073709551504#64]) u.mem
      w.mem := range ▸ keepW
  obtain ⟨pcW, r, m1⟩ := w
  obtain ⟨pc, top, kept⟩ := site
  dsimp only at *
  subst pc
  have all := relocate_all held
  have liveW := mover_back (relocate_live held) top kept
  obtain ⟨v, path, pc, regs, keepV, first, end_, stop⟩ := moverInstall
    (numeric.mover fixed.ses work') (mover_all liveW).2.2.2.2.1
    ((kept 22 (by decide)).trans all.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ((kept 23 (by decide)).trans all.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ((kept 20 (by decide)).trans q20) writeVec fixed.vecEven
  have vecIn : ∀ r ∈ [(E.vec, 24)], ∃ q ∈ S :: (stackBlocks array (grown rows.length)
      (rows ++ [⟨a, c, bytes⟩]) ++ (scriptBlocks old room ++ (temp ++ mine))), Part r q :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.inside⟩
  refine .code path (finish v ?_ (work'.changes keepV vecIn) first end_ stop pc
    (regs ▸ liveW))
  have k3 : H.Keeps [(E.vec, 24)] m1 v.mem := .changes keepV fun r mem =>
    work'.owned (vecIn r mem)
  rw [blocks_some (by omega)]
  exact (keepW.mono (by simp [spots, growLower])).trans (k3.mono (by simp))

/-- The outer block is full. -/
private theorem Stage.moveGrow (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + units (24 * grown rows.length)) u.mem n old room last out
      cap rows (scriptBlocks a c ++ temp)) (v : ByteVector u.mem (E.sp + o) a c bytes)
    (place : InBody (o, 24)) (level : o.toNat % 8 = 0)
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (short : bytes.length ≤ 520) (full : rows.length = cap) (few : rows.length ≤ 4000000)
    (pc : u.pc = coreRV64StackMoveBase + 112)
    (live : Regs (moverLive g E.sp E.vec cell) u.regs) (r8 : u.regs 8 = nextPlace out rows)
    (r11 : u.regs 11 = E.sp + o) (r10 : u.regs 10 = E.vec) (r16 : u.regs 16 = nextPlace out rows)
    (saves : Slots u.mem E.sp (moverSaved g (readLE base cell 8) back))
    (same : BodyKept E (o, 24) m u.mem)
    (done : MoveDone p H lib post S base start cell E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp g back o m) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have srcIn : Part (E.sp + o, 24) S := fixed.frame.slot o 24 place.fit
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have readSrc : Span p.readable (E.sp + o) 24 :=
    span_part fixed.ses.read srcIn ⟨_, fixed.ses.last⟩
  have writeSrc : Span p.writable (E.sp + o) 24 := span_part fixed.ses.write srcIn fixed.ses.gap
  have free' := growLower_free g (readLE base cell 8) back
  have lowers {os : List (Word × Nat)} (sub : ∀ q ∈ os, q ∈ growLower) :
      ∀ r ∈ spots E.sp os, ∃ q, r = (E.sp + q.1, q.2) ∧ q ∈ growLower := by
    intro r mem
    obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨q, rfl, sub q own⟩
  -- the request
  obtain ⟨pcU, r, m1⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, q, call, count, liveQ, q8, q21, q23, q24, spill, keep⟩ := moverRequest
    (numeric.mover fixed.ses h.work) room' live r8 r10 r11 r16 readVec fixed.vecEven h.stack.first
    few (fixed.third.now h.work) fixed.third.read (fixed.most.now h.work) fixed.most.read
  have kept : H.Keeps (spots E.sp moverSpill) m1 t.mem :=
    .changes keep (fixed.frame.owned h.work (by decide))
  have stage1 := h.changes fixed keep (by decide) (by decide)
  have blocks : ∀ b ∈ scriptBlocks a c, b ∈ scriptBlocks a c ++ temp := fun b mem =>
    List.mem_append_left _ mem
  have v1 := h.vectorSlots fixed v place.fit blocks kept (fun z mem =>
    place.apart ((by decide : ∀ z ∈ moverSpill, Beneath z) z mem)) (by decide)
  have saved1 := h.savedKept fixed saves kept place (saved_low _ _ _) fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by decide) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).2⟩)
  have same1 := same.trans (h.bodyKept fixed kept fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by decide) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).1⟩))
  have pos : 0 < 24 * grown rows.length := by unfold grown; omega
  refine .code path (stage1.createInLarge (d := 18446744073709551504#64) (by decide) fixed call
    (by decide) count pos (by unfold grown largeLimit; omega) fun w site effect stage2 => ?_)
  have nonnull := effect.nonzero
  have keepW := effect.keeps
  have v2 := stage1.vectorSlots fixed v1 place.fit blocks keepW (fun z mem =>
    place.apart ((by decide : ∀ z ∈ [lowSlot 18446744073709551504#64], Beneath z) z mem))
    (by decide)
  have saved2 := stage1.savedKept fixed saved1 keepW place (saved_low _ _ _) fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by simp [growLower]) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).2⟩)
  have same2 := same1.trans (stage1.bodyKept fixed keepW fun r mem => by
    obtain ⟨q, eq, own⟩ := lowers (by simp [growLower]) r mem
    exact .inr (.inr ⟨q, eq, .inr (free' q own).1⟩))
  have spill2 := (stage1.slotRead (z := (18446744073709551512#64, 8)) fixed keepW (by decide)
    (beside_spots (by decide))).trans spill
  have size : 24 * rows.length ≤ 24 * grown rows.length := by unfold grown; omega
  have own : (w.regs 10, 24 * grown rows.length) ∈
      (w.regs 10, 24 * grown rows.length) :: (scriptBlocks a c ++ temp) := List.mem_cons_self
  have listed : (w.regs 10, 24 * grown rows.length) ∈ stageBlocks old room out cap rows
      ((w.regs 10, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)) ++ mine :=
    List.mem_append_left _ (by simp [stageBlocks])
  have place' := place_inside (array := w.regs 10) _ (few.trans (by decide))
  have writes (r : Word × Nat) (part : Part r (w.regs 10, 24 * grown rows.length)) :
      Span p.writable r.1 r.2 :=
    fixed.ses.writable stage2.work ⟨_, List.mem_cons_of_mem _ listed, part⟩
  have null : rows.length = 0 ↔ out = 0 := by rw [full]; exact h.stack.null
  have outBlock (some : rows.length ≠ 0) : (out, 24 * rows.length) ∈ stageBlocks old room out cap
      rows ((w.regs 10, 24 * grown rows.length) :: (scriptBlocks a c ++ temp)) ++ mine := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    rw [← full, blocks_some (by omega)]
    exact List.mem_singleton_self _
  have outRead : Span p.readable out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none, null.mp none]
      exact ⟨by decide, fun i lt => by omega⟩
    · exact fixed.ses.readable stage2.work (r := (_, _))
        ⟨_, List.mem_cons_of_mem _ (outBlock none), .refl⟩
  have apart : DisjointRead (w.regs 10) (24 * rows.length) out (24 * rows.length) := by
    by_cases none : rows.length = 0
    · rw [none]
      exact fun i lt => by omega
    · have pairs := (List.pairwise_append.mp (List.pairwise_append.mp stage2.work.apart).1).2.1
      have cross := (List.pairwise_append.mp pairs).2.2 (out, 24 * rows.length) (by
        refine List.mem_append_left _ ?_
        rw [← full, blocks_some (by omega)]
        exact List.mem_singleton_self _) _ own
      exact (cross.symm.mono (Part.head size)).reads
  obtain ⟨pcW, r2, m2⟩ := w
  obtain ⟨pcE, top2, kept2⟩ := site
  dsimp only at *
  subst pcE
  have evenA : (r2 10).toNat % 8 = 0 := by
    have := effect.aligned
    omega
  have away2 : Apart (r2 10, 24 * grown rows.length) S := stage2.tempAway own
  have fits24 : ∀ z ∈ [(o, 24)], (z.1 + 65776#64).toNat + z.2 ≤ 67520 :=
    List.forall_mem_singleton.mpr place.fit
  obtain ⟨t3, path3, one, two, keepOne, h0, h8, h16, zero, moved, rest⟩ := moverHeaders
    (numeric.mover fixed.ses stage2.work) room' (mover_back liveQ top2 kept2)
    ((kept2 8 (by decide)).trans q8) ((kept2 21 (by decide)).trans q21)
    ((kept2 23 (by decide)).trans q23) ((kept2 24 (by decide)).trans q24) rfl spill2 readVec
    fixed.vecEven (by rw [stage2.stack.stop, full]) (writes _ place') evenA readSrc writeSrc
    (slot_even fixed level) ((away2.mono place').mono_right srcIn) v2.first v2.last v2.stop few
    (writes _ (Part.head size)) outRead h.even apart null fixed.span.read
    (fun heap keep => fixed.span.now (stage2.fill (os := [(o, 24)]) fixed keep
      (List.forall_mem_singleton.mpr free) fits24).work)
  refine .code path3 ?_
  -- the new header
  have wide : Changes ((r2 10, 24 * grown rows.length) :: spots E.sp [(o, 24)]) m2 one :=
    keepOne.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, place'⟩,
      List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .refl⟩⟩)
  have stageOne := stage2.fill (os := [(o, 24)]) fixed wide (List.forall_mem_singleton.mpr free)
    fits24
  have keepH : H.Keeps ((r2 10, 24 * grown rows.length) :: spots E.sp [(o, 24)]) m2 one :=
    .changes wide (List.forall_mem_cons.mpr
      ⟨stage2.work.owned ⟨_, List.mem_cons_of_mem _ listed, .refl⟩,
        List.forall_mem_singleton.mpr (stage2.work.owned ⟨S, List.mem_cons_self, srcIn⟩)⟩)
  have each : ∀ r ∈ (r2 10, 24 * grown rows.length) :: spots E.sp [(o, 24)], Apart r S ∨
      Part r (E.vec, 24) ∨ ∃ q, r = (E.sp + q.1, q.2) ∧ q = (o, 24) :=
    List.forall_mem_cons.mpr ⟨.inl away2, List.forall_mem_singleton.mpr
      (.inr (.inr ⟨_, rfl, rfl⟩))⟩
  have others : ∀ b ∈ scriptBlocks a c, Apart (r2 10, 24 * grown rows.length) b := by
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
  have keepT' : H.Keeps [(r2 10, 24 * grown rows.length)] one two := .changes keepT
    (List.forall_mem_singleton.mpr (stageOne.work.owned
      ⟨_, List.mem_cons_of_mem _ listed, .refl⟩))
  have keepAll := keepH.trans (keepT'.mono (by simp))
  have up : InBody (o, 8) := by unfold InBody at place ⊢; dsimp only at *; omega
  exact stageTwo.moveSwap numeric fixed headers place short full few nonnull evenA
    (stage2.savedKept fixed saved2 keepAll place (saved_low _ _ _) fun r mem =>
      (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))
    ((stageOne.slotRead (z := (o, 8)) fixed keepT' up.fit
      (List.forall_mem_singleton.mpr (.inl away2))).trans zero)
    (same2.trans (stage2.bodyKept fixed keepAll fun r mem =>
      (each r mem).imp_right (Or.imp_right fun ⟨q, eq, at_⟩ => ⟨q, eq, .inl at_⟩))) rest done

/-- A handler moves a vector of its frame onto the stack. -/
theorem Stage.moveCall (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + growth rows.length cap) u.mem n old room last out cap rows
      (scriptBlocks a c ++ temp))
    (v : ByteVector u.mem (E.sp + o) a c bytes) (place : InBody (o, 24))
    (level : o.toNat % 8 = 0) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (call : Calling E.sp g m coreRV64StackMoveBase back u) (even : back.toNat % 2 = 0)
    (at_ : u.regs 10 = E.vec) (from_ : u.regs 11 = E.sp + o)
    (few : rows.length ≤ 4000000) (short : bytes.length ≤ 520)
    (next : ∀ w out' cap', CallSite E.sp g back w → readLE w.mem (E.sp + o) 8 = 0 →
      BodyKept E (o, 24) u.mem w.mem →
      Stage H S base start E mine k w.mem n old room last out' cap' (rows ++ [⟨a, c, bytes⟩]) temp →
      Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  -- the epilogue
  have leave : MoveDone p H lib post S base start cell E mine k n old room last
      (rows ++ [⟨a, c, bytes⟩]) temp u.regs back o u.mem := by
    intro w out' cap' pc live saves zero same stage
    obtain ⟨pcW, r, m0⟩ := w
    dsimp only at *
    subst pc
    obtain ⟨t, path, pc, kept, mem⟩ := moverLeave (numeric.mover fixed.ses stage.work) room'
      (fixed.frame.seen fixed.ses stage.work) live even saves call.top
    exact .code path (next t out' cap' ⟨pc, (kept 2 (by decide)).trans call.top, fun j mem =>
      (kept j (List.mem_cons_of_mem _ mem)).trans (call.kept j mem)⟩ (mem ▸ zero)
      (mem ▸ same) (mem ▸ stage))
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, -, link, top, -⟩ := call
  dsimp only at *
  obtain ⟨t, path, pc, live, r8, r10, r11, r16, keep, saves⟩ := moverEnter
    (numeric.mover fixed.ses h.work) room' (fixed.frame.seen fixed.ses h.work) top link at_ from_
    (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven h.stack.last
    h.stack.stop fixed.apart
  have low : ∀ z ∈ moverSlots, Beneath z ∧ (z.1 + 65776#64).toNat + z.2 ≤ 67520 := by decide
  have stage1 := h.changes fixed keep (by decide) (by decide)
  have blocks : ∀ b ∈ scriptBlocks a c, b ∈ scriptBlocks a c ++ temp := fun b mem =>
    List.mem_append_left _ mem
  have keep1 : H.Keeps (spots E.sp moverSlots) m0 t.mem :=
    .changes keep (fixed.frame.owned h.work (by decide))
  have v1 := h.vectorSlots fixed v place.fit blocks keep1 (fun z mem =>
    place.apart (low z mem).1) (by decide)
  have same1 : BodyKept E (o, 24) m0 t.mem := h.bodyKept fixed keep1 fun r mem => by
    obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
    exact .inr (.inr ⟨q, rfl, .inr (low q own).1⟩)
  refine .code path ?_
  have fits := h.stack.fits
  by_cases some : rows.length < cap
  · -- there is room for one more header
    have ne : ¬out + word (24 * rows.length) = out + word (24 * cap) := nextPlace_ne h some
    rw [ite_eq_right ne] at pc
    exact (stage1.less (by have := growth_pos rows.length cap; omega)).moveFit numeric
      fixed v1 place level free short some pc live r8 r11 r10 saves same1 leave
  -- the outer block is full
  have full : rows.length = cap := by omega
  rw [ite_eq_left (by rw [full])] at pc
  rw [growth_full full.ge] at stage1
  exact stage1.moveGrow numeric fixed v1 place level free short full few pc live r8 r11 r10
    (r16.trans (by rw [nextPlace, full])) saves same1 leave

end BtcLean.Impl.ISA.RV64.CoreEval

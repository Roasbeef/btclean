import BtcLean.Impl.ISA.RV64.CoreEvalTuckSaveCode

/-!
  # The headers that OP_TUCK moves on RV64

  Checked claims:
  * `tuckShift`: the code moves the two top headers up by one place. It writes
    the header of the second copy to the free place below them and clears that
    header in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def moveRaw := isa_region coreRV64EvalScript 3670 194
private def moveCode := moveRaw.val
private def moveSlice : Slice := ⟨3670, moveCode, by decide +kernel, _, by decide +kernel,
  moveRaw.property⟩

/-- Three words in a row. -/
def Three (m : Memory) (a x y z : Word) : Prop :=
  readLE m a 8 = x ∧ readLE m (a + 8#64) 8 = y ∧ readLE m (a + 16#64) 8 = z

/-- The ranges that change. -/
def tuckRanges (E : EvalCall) (head : Word) : List (Word × Nat) :=
  (head, 72) :: (E.vec + 8#64, 8) :: spots E.sp [(872#64, 24)]

variable {p : Permissions} {start m : Memory} {pc : Word} {E : EvalCall} {out head : Word}
  {r : Nat → Word} {count cap : Nat} {a0 a1 a2 b0 b1 b2 c0 c1 c2 : Word}

/-- The code moves the top header up by one place and clears its old place. -/
private theorem tuckTop (body : Body p m E out (count + 2) cap) (some : count + 2 < cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count)) (r26 : r 26 = head)
    (r25 : r 25 = head + 48#64) (h : Three m head a0 a1 a2) (h' : Three m (head + 24#64) b0 b1 b2)
    (h'' : Three m (E.sp + 872#64) c0 c1 c2) :
    CheckedArrives p ⟨evalEntry + 3670, r, m⟩ (fun t =>
      Changes (tuckRanges E head) m t.mem ∧ Three t.mem head a0 a1 a2 ∧
      Three t.mem (head + 24#64) 0 0 0 ∧ Three t.mem (head + 48#64) b0 b1 b2 ∧
      Three t.mem (E.sp + 872#64) c0 c1 c2 ∧ readLE t.mem (E.vec + 8#64) 8 = head + 72#64 ∧
      Reach E 3734 [(8, head + 24#64), (20, third), (25, head + 48#64), (26, 1#64)] t) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have R := body.read count 3 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have F := body.frameAway (i := count) (j := 3) (by decide) (by omega)
  have V := body.apart count 3 (by decide) (by omega)
  have G := body.vecAway (i := count) (j := 3) (by decide) (by omega)
  have K := body.frameVec
  have even := body.even count
  have last := body.last
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have w8 := field_access body.writeVec body.evenVec 8#64 8 (by decide) (by decide)
  have ratio := body.ratio
  have ratioRead := body.ratioRead
  have ratioAway := body.ratioAway count 3 (by decide) (by omega)
  have room := body.room
  rw [end_of at_] at last
  rw [← at_] at R W F V G even ratioAway
  simp only [word, Nat.reduceMul] at last R W F V G ratioAway
  obtain ⟨⟨⟨R0, R1, R2⟩, R3, R4, R5⟩, R6, R7, R8⟩ := threeFields R even
  obtain ⟨⟨⟨W0, W1, W2⟩, W3, W4, W5⟩, W6, W7, W8⟩ := threeFields W even
  unfold Three at *
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h' h'' ⊢
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := h'
  obtain ⟨h6, h7, h8⟩ := h''
  have third_ : moveSlice.base + 2795042#64 = thirdAt := by decide
  refine enterSlice moveSlice moveCode 0 body.linked rfl (by decide) fun code ex => ?_
  have back : head + (24#64 + -head) = 24#64 := by
    rw [BitVec.add_comm 24#64, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self,
      BitVec.zero_add]
  have one : BitVec.sshiftRight 24#64 3 * third = 1#64 := by decide
  have more : ((24#64 : Word).toInt ≤ (0#64 : Word).toInt) = False := by decide
  rv_steps 8 code ex room [r2, r9, r26, last, third_, ratio, h3, h4, h5, back, one, more]
  refine ⟨_, .refl, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
      simp [Regs, put_apply, r25]⟩
  · unfold tuckRanges
    rv_moves
  all_goals rv_norm [otherField G, otherFirst G, otherField V, otherFirst V,
    X86.StackReads.beyond F, X86.StackReads.beyond K, h0, h1, h2, h6, h7, h8, BitVec.add_zero]

/-- The loop moves the header below it to the cleared place. It has one round. -/
private theorem tuckMove (body : Body p start E out (count + 2) cap) (some : count + 2 < cap)
    (linked : Linked p m) (at_ : head = out + word (24 * count))
    (site : Reach E 3734 [(8, head + 24#64), (20, third), (25, head + 48#64), (26, 1#64)]
      ⟨pc, r, m⟩)
    (h : Three m head a0 a1 a2) (h' : Three m (head + 24#64) 0 0 0)
    (h'' : Three m (head + 48#64) b0 b1 b2) (hc : Three m (E.sp + 872#64) c0 c1 c2)
    (end_ : readLE m (E.vec + 8#64) 8 = head + 72#64) :
    CheckedArrives p ⟨pc, r, m⟩ (fun t =>
      Changes (tuckRanges E head) m t.mem ∧ Three t.mem head 0 0 0 ∧
      Three t.mem (head + 24#64) a0 a1 a2 ∧ Three t.mem (head + 48#64) b0 b1 b2 ∧
      Three t.mem (E.sp + 872#64) c0 c1 c2 ∧ readLE t.mem (E.vec + 8#64) 8 = head + 72#64 ∧
      Reach E 3788 [(20, third), (25, head + 48#64)] t) := by
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have R := body.read count 3 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have F := body.frameAway (i := count) (j := 3) (by decide) (by omega)
  have G := body.vecAway (i := count) (j := 3) (by decide) (by omega)
  have even := body.even count
  have room := body.room
  rw [← at_] at R W F G even
  simp only [Nat.reduceMul] at R W F G
  obtain ⟨⟨⟨R0, R1, R2⟩, R3, R4, R5⟩, R6, R7, R8⟩ := threeFields R even
  obtain ⟨⟨⟨W0, W1, W2⟩, W3, W4, W5⟩, W6, W7, W8⟩ := threeFields W even
  unfold Three at *
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h' h'' hc ⊢
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨z0, z1, z2⟩ := h'
  obtain ⟨h3, h4, h5⟩ := h''
  obtain ⟨h6, h7, h8⟩ := hc
  refine enterSlice moveSlice moveCode 64 linked rfl (by decide) fun code ex => ?_
  rv_steps 8 code ex room [regs, h0, h1, h2, z0, z1, z2, beq_self_eq_true, bne]
  refine ⟨_, .refl, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
      simp [Regs, put_apply, regs]⟩
  · unfold tuckRanges
    rv_moves
  all_goals rv_norm [otherField G, otherFirst G, firstField G, X86.StackReads.beyond F,
    X86.StackReads.beyondTop F, h3, h4, h5, h6, h7, h8, end_, BitVec.add_zero]

/-- The code writes the header of the copy to the free place. -/
private theorem tuckPlace (body : Body p start E out (count + 2) cap) (some : count + 2 < cap)
    (linked : Linked p m) (at_ : head = out + word (24 * count))
    (site : Reach E 3788 [(20, third), (25, head + 48#64)] ⟨pc, r, m⟩)
    (h : Three m head 0 0 0) (h' : Three m (head + 24#64) a0 a1 a2)
    (h'' : Three m (head + 48#64) b0 b1 b2) (hc : Three m (E.sp + 872#64) c0 c1 c2)
    (end_ : readLE m (E.vec + 8#64) 8 = head + 72#64) :
    CheckedArrives p ⟨pc, r, m⟩ (fun t =>
      Changes (tuckRanges E head) m t.mem ∧ Three t.mem head c0 c1 c2 ∧
      Three t.mem (head + 24#64) a0 a1 a2 ∧ Three t.mem (head + 48#64) b0 b1 b2 ∧
      readLE t.mem (E.vec + 8#64) 8 = head + 72#64 ∧ Reach E 3864 [(20, third)] t) := by
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have R := body.read count 3 (by decide) (by omega)
  have W := body.write count 3 (by decide) (by omega)
  have D := body.away count 3 (by decide) (by omega)
  have G := body.vecAway (i := count) (j := 3) (by decide) (by omega)
  have away := body.awayVec
  have even := body.even count
  have room := body.room
  rw [← at_] at R W D G even
  simp only [Nat.reduceMul] at R W D G
  obtain ⟨⟨⟨R0, R1, R2⟩, R3, R4, R5⟩, R6, R7, R8⟩ := threeFields R even
  obtain ⟨⟨⟨W0, W1, W2⟩, W3, W4, W5⟩, W6, W7, W8⟩ := threeFields W even
  unfold Three at *
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h' h'' hc ⊢
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨z0, z1, z2⟩ := h'
  obtain ⟨h3, h4, h5⟩ := h''
  obtain ⟨h6, h7, h8⟩ := hc
  refine enterSlice moveSlice moveCode 118 linked rfl (by decide) fun code ex => ?_
  rv_steps 7 code ex room [r2, regs, h0, h1, h2, h6, h7, h8, beq_self_eq_true]
  refine ⟨_, .refl, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_,
    ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
      simp [Regs, put_apply, regs]⟩
  · unfold tuckRanges
    rv_moves
  all_goals rv_norm [otherField G, otherFirst G, firstField G, foreignField D, foreignFirst D,
    foreignField away, z0, z1, z2, h3, h4, h5, end_, BitVec.add_zero]

/-- The header of the copy is below the two top headers. -/
theorem tuckShift (body : Body p m E out (count + 2) cap) (some : count + 2 < cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count)) (r26 : r 26 = head)
    (r25 : r 25 = head + 48#64) (h : Three m head a0 a1 a2) (h' : Three m (head + 24#64) b0 b1 b2)
    (h'' : Three m (E.sp + 872#64) c0 c1 c2) :
    CheckedArrives p ⟨evalEntry + 3670, r, m⟩ (fun t =>
      Changes (tuckRanges E head) m t.mem ∧ Three t.mem head c0 c1 c2 ∧
      Three t.mem (head + 24#64) a0 a1 a2 ∧ Three t.mem (head + 48#64) b0 b1 b2 ∧
      readLE t.mem (E.vec + 8#64) 8 = head + 72#64 ∧ Reach E 3864 [(20, third)] t) := by
  have inside : ∀ r ∈ tuckRanges E head, Span p.writable r.1 r.2 := by
    have := body.write count 3 (by decide) (by omega)
    rw [← at_] at this
    exact List.forall_mem_cons.mpr ⟨this, List.forall_mem_cons.mpr
      ⟨(field_access body.writeVec body.evenVec 8#64 8 (by decide) (by decide)).2,
        List.forall_mem_singleton.mpr (body.room.own 872#64 24 (by decide))⟩⟩
  obtain ⟨⟨pc1, r1, m1⟩, path1, keep1, x1, y1, z1, c1, e1, site1⟩ :=
    tuckTop body some hold at_ r26 r25 h h' h''
  have linked1 := body.linked.changes keep1 inside
  obtain ⟨⟨pc2, r2, m2⟩, path2, keep2, x2, y2, z2, c2, e2, site2⟩ :=
    tuckMove body some linked1 at_ site1 x1 y1 z1 c1 e1
  obtain ⟨t, path3, keep3, x3, y3, z3, e3, site3⟩ :=
    tuckPlace body some (linked1.changes keep2 inside) at_ site2 x2 y2 z2 c2 e2
  exact ⟨t, (path1.trans path2).trans path3, (keep1.trans keep2).trans keep3, x3, y3, z3, e3,
    site3⟩

end BtcLean.Impl.ISA.RV64.CoreEval

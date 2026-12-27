import BtcLean.Impl.ISA.RV64.SigHashesMoves

/-!
  # The double hashes of newTxSigHashes on RV64

  An input with the version 0 rules needs the hash of each of the first three
  hashes. newTxSigHashes calls Sum256 for each of them and copies the result two
  times in its frame before it goes to the object.

  Checked claims:
  * Without such an input the function skips the double hashes.
  * The function passes the hash at offset 96, 128 and 160 of the result to
    Sum256 and stores the new hash at offset 0, 32 and 64.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 : Word}
  {depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {w w1 w2 w3 w4 w5 : Nat → Word}

/-- The words that the function keeps during the double hashes. They include
the addresses of all hashes. -/
abbrev doubleFields (link tx ptr len cap o v0 v1 : Word) : Fields :=
  (224, 8, o + 64) :: (232, 8, o + 32) :: baseFields link tx ptr len cap o v0 v1

/-- The test of a flag byte. -/
theorem flagged (v : Word) : (v &&& 0xff == (0 : Word)) = decide (v &&& 0xff = 0) := rfl

/-- Without an input for the version 0 rules the function skips the double hashes. -/
theorem skipOld (code : Linked p I start (body, btcdRV64NewTxSigHashesBody)) {known : Fields}
    (h : Filling p H sp g depth I start o (body + 966) (baseFields link tx ptr len cap o v0 v1)
      known cost s) (r10 : s.regs 10 = o) (none : v0 &&& 0xff = 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (body + 1762) (bodyFields link tx ptr len cap o v0 v1)
        known cost u ∧ u.regs 10 = o := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 139) 1 = v0 &&& 0xff := h.know (139, 1, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨_, .refl, (h.forget (by simp +contextual) fun _ h => h).goto
    ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, r10⟩

/-- With such an input the function hashes the hash of the outpoints again. -/
theorem firstSum (code : Linked p I start (body, btcdRV64NewTxSigHashesBody)) {known : Fields}
    (h : Filling p H sp g depth I start o (body + 966) (baseFields link tx ptr len cap o v0 v1)
      known cost s) (r10 : s.regs 10 = o) (old : v0 &&& 0xff ≠ 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64Sha256TrampolineBase
        (doubleFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 1 = body + 998 ∧
        u.regs 10 = o + 96 ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 139) 1 = v0 &&& 0xff := h.know (139, 1, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by simpa using old)]
  rv_window text ex
  simp only [h.stack, r10]
  refine seatOne h.seat code 232 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, r10]
  refine seatOne seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a1 : readLE m1 (sp + 256) 8 = o + 96 := seat.locals.holds (256, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a1]
  exact ⟨h.get (by decide), _, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The hash of the outpoints goes to its place, and the function hashes the
hash of the sequence numbers again. -/
theorem secondSum (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 998)
      (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64Sha256TrampolineBase
        (doubleFields link tx ptr len cap o v0 v1)
        (quad 0 w ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1))) cost u ∧
        u.regs 1 = body + 1256 ∧ u.regs 10 = o + 128 ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 := by
  refine (h.shifted (b := body + 1008) (c := body + 1080) (i := 8) (off := 140) code
    (by steer 1008) (Linked.slice code 1008 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  refine (ht.shifted (b := body + 1090) (c := body + 1162) (i := 140) (off := 74) code
    (by steer 1090) (Linked.slice code 1090 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 1172)
      (quad 74 w ++ (quad 140 w ++ (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)))
        (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)) cost u ∧
      u.regs 8 = sp + word 74 ∧ u.regs 7 = o + word 0 ∧ u.regs 6 = sp + word 74 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
    rv_until text ex 1172
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl, (BitVec.add_zero _).symm, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 1172 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide) (of_decide_eq_true rfl)
    (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 1172 + 72 = body + 1244)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 248) 8 = o + 128 := ht.know (248, 8, _) (by simp)
  rv_window text ex
  simp only [ht.stack, a0]
  exact ⟨ht.get (by decide), _, .refl, (ht.forget (fun f mem => by
    simp only [List.mem_append]
    exact .inr (.inr (.inr mem))) fun _ h => h).goto
    ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl, by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The hash of the sequence numbers goes to its place, and the function
hashes the hash of the outputs again. -/
theorem thirdSum (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1256)
      (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1))) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64Sha256TrampolineBase
        (doubleFields link tx ptr len cap o v0 v1)
        (quad 32 w ++ (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)))) cost u ∧
        u.regs 1 = body + 1514 ∧ u.regs 10 = o + 160 ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 := by
  refine (h.shifted (b := body + 1266) (c := body + 1338) (i := 8) (off := 140) code
    (by steer 1266) (Linked.slice code 1266 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  refine (ht.shifted (b := body + 1348) (c := body + 1420) (i := 140) (off := 74) code
    (by steer 1348) (Linked.slice code 1348 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 1430)
      (quad 74 w ++ (quad 140 w ++ (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)))
        (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1))) cost u ∧
      u.regs 8 = sp + word 74 ∧ u.regs 7 = o + word 32 ∧ u.regs 6 = sp + word 74 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 232) 8 = o + 32 := ht.know (232, 8, _) (by simp)
    rv_until text ex 1430
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 1430 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide) (of_decide_eq_true rfl)
    (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 1430 + 72 = body + 1502)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 240) 8 = o + 160 := ht.know (240, 8, _) (by simp)
  rv_window text ex
  simp only [ht.stack, a0]
  exact ⟨ht.get (by decide), _, .refl, (ht.forget (fun f mem => by
    simp only [List.mem_append]
    exact .inr (.inr (.inr mem))) fun _ h => h).goto
    ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl, by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The hash of the outputs goes to its place. -/
theorem lastDouble (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1514)
      (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)
      (quad 32 w5 ++ (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)))) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (body + 1762) (bodyFields link tx ptr len cap o v0 v1)
        (quad 64 w ++ (quad 32 w5 ++ (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)))))
        cost u ∧ u.regs 10 = o := by
  refine (h.shifted (b := body + 1524) (c := body + 1596) (i := 8) (off := 140) code
    (by steer 1524) (Linked.slice code 1524 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  refine (ht.shifted (b := body + 1606) (c := body + 1678) (i := 140) (off := 74) code
    (by steer 1606) (Linked.slice code 1606 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 1688)
      (quad 74 w ++ (quad 140 w ++ (quad 8 w ++ doubleFields link tx ptr len cap o v0 v1)))
        (quad 32 w5 ++ (quad 0 w4 ++ (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)))) cost u ∧
      u.regs 8 = sp + word 74 ∧ u.regs 7 = o + word 64 ∧ u.regs 6 = sp + word 74 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 224) 8 = o + 64 := ht.know (224, 8, _) (by simp)
    rv_until text ex 1688
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 1688 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide) (of_decide_eq_true rfl)
    (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 1688 + 72 = body + 1760)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
  rv_until text ex 1762
  simp only [ht.stack, a0]
  exact ⟨ht.get (by decide), _, .refl, (ht.forget (fun f mem => by
    simp only [List.mem_append]
    exact .inr (.inr (.inr (by simp only [List.mem_cons] at mem ⊢; tauto)))) fun _ h => h).goto
    ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.SigHashes

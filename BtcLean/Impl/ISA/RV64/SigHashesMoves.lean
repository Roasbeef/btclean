import BtcLean.Impl.ISA.RV64.SigHashesFill

/-!
  # The first three hashes of newTxSigHashes on RV64

  After each call of a hash function newTxSigHashes copies the hash to its
  frame, copies it from there to the result, and calls the next function.

  Checked claims:
  * The hash of the outpoints goes to offset 96 of the result.
  * The hash of the sequence numbers goes to offset 128.
  * The hash of the outputs goes to offset 160.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 a b c : Word}
  {depth cost i off : Nat} {I : Word → Prop} {start : Memory} {s : State} {w w1 w2 : Nat → Word}
  {l known : Fields}

/-- A block prepares a copy, and its loop moves a hash inside the frame. -/
theorem Filling.shifted (h : Filling p H sp g depth I start o a l known cost s)
    (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (steer : Steers p body btcdRV64NewTxSigHashesBody a b i off)
    (loop : Linked p I start (b, ByteLoop.fromLocal)) (held : ∀ f ∈ quad i w, f ∈ l)
    (avoid : Avoid l [(off, 32)] 320) (joins : b + 72 = c := by decide)
    (gap : off + 32 ≤ i ∨ i + 32 ≤ off := by decide) (low : i + 32 ≤ 320 := by decide)
    (fits : Within [(off, 32)] bodyArea := by decide) (inner : off + 32 ≤ 320 := by decide) :
    CheckedArrives p s (Filling p H sp g depth I start o c (quad off w ++ l) known cost) := by
  refine CheckedArrives.next (from_pc h.pc (steer code.1 s.regs s.mem
    (code.now h.seat.locals.frame))) fun t ⟨at_, t8, t7, t6, tm⟩ => ?_
  rw [h.stack] at t8 t7 t6
  have ht := h.goto ⟨at_.1, at_.2.1.trans h.stack, at_.2.2.trans h.thread⟩ tm
  refine (ht.copied loop t8 t7 t6 held gap low avoid fits inner).next fun u ⟨hu, _⟩ => ?_
  rw [joins] at hu
  exact ⟨u, .refl, hu⟩

/-- The hash of the outpoints goes to its place, and the function asks for the
hash of the sequence numbers. -/
theorem movePrevs (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 444)
      (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1) [] cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64HashSequenceBase
        ((256, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1) (quad 96 w) cost u ∧
        u.regs 10 = tx ∧ u.regs 1 = body + 620 := by
  have aim : CheckedArrives p s fun u => Filling p H sp g depth I start o (body + 462)
      ((256, 8, o + 96) :: (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1)) [] cost u ∧
      u.regs 8 = sp + word 8 ∧ u.regs 7 = sp + word 140 ∧ u.regs 6 = sp + word 8 + 32 := by
    refine from_pc h.pc ?_
    have text := code.now h.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE s.mem (sp + 272) 8 = o := h.know (272, 8, _) (by simp)
    rv_window text ex
    simp only [h.stack, a0]
    refine ⟨h.get (by decide), seatOne h.seat code 256 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
    rv_until text ex 462
    simp only [h.stack]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.copied (Linked.slice code 462 (by decide +kernel)) t8 t7 t6
    (fun f mem => .tail _ (List.mem_append_left _ mem)) (by decide) (by decide)
    (of_decide_eq_true rfl) (by decide) (by decide)).next fun t ⟨ht, _⟩ => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 542)
      (quad 140 w ++ (256, 8, o + 96) :: (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1)) []
        cost u ∧
      u.regs 8 = sp + word 140 ∧ u.regs 7 = o + word 96 ∧ u.regs 6 = sp + word 140 + 32 := by
    refine from_pc (ht.pc.trans (by decide : body + 462 + 72 = body + 534)) ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 256) 8 = o + 96 := ht.know (256, 8, _) (by simp)
    rv_until text ex 542
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 542 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide) (List.forall_mem_nil _)
    (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 542 + 72 = body + 614)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 288) 8 = tx := ht.know (288, 8, _) (by simp)
  rv_window text ex
  simp only [ht.stack, a0]
  exact ⟨ht.get (by decide), _, .refl, (ht.forget (by simp +contextual) (by simp)).goto
    ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl, rfl, by change _ + _ = _; decide⟩

/-- The hash of the sequence numbers goes to its place, and the function asks
for the hash of the outputs. -/
theorem moveSeqs (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 620)
      (quad 8 w ++ (256, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1) (quad 96 w1)
      cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64HashOutputsBase
        ((248, 8, o + 128) :: (256, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
        (quad 128 w ++ quad 96 w1) cost u ∧ u.regs 10 = tx ∧ u.regs 1 = body + 796 := by
  refine (h.shifted (b := body + 630) (c := body + 702) (i := 8) (off := 140) code (by steer 630)
    (Linked.slice code 630 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 718)
      ((248, 8, o + 128) :: (quad 140 w ++ (quad 8 w ++ (256, 8, o + 96) ::
        bodyFields link tx ptr len cap o v0 v1))) (quad 96 w1) cost u ∧
      u.regs 8 = sp + word 140 ∧ u.regs 7 = o + word 128 ∧ u.regs 6 = sp + word 140 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
    rv_window text ex
    simp only [ht.stack, a0]
    refine ⟨ht.get (by decide), seatOne ht.seat code 248 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
    rv_until text ex 718
    simp only [ht.stack]
    exact ⟨_, .refl, ⟨by dsimp only; decide, ht.stack, ht.thread, seat⟩, rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 718 (by decide +kernel)) t8 t7 t6
    (fun f mem => .tail _ (List.mem_append_left _ mem)) (by decide) (of_decide_eq_true rfl)
    (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 718 + 72 = body + 790)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 288) 8 = tx := ht.know (288, 8, _) (by simp)
  rv_window text ex
  simp only [ht.stack, a0]
  exact ⟨ht.get (by decide), _, .refl, (ht.forget (by simp +contextual) fun _ h => h).goto
    ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl, rfl, by change _ + _ = _; decide⟩

/-- The words that the function keeps after the first three hashes. They
include the addresses of the hashes. -/
abbrev baseFields (link tx ptr len cap o v0 v1 : Word) : Fields :=
  (240, 8, o + 160) :: (248, 8, o + 128) :: (256, 8, o + 96) ::
    bodyFields link tx ptr len cap o v0 v1

/-- The hash of the outputs goes to its place. -/
theorem moveOuts (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 796)
      (quad 8 w ++ (248, 8, o + 128) :: (256, 8, o + 96) ::
        bodyFields link tx ptr len cap o v0 v1) (quad 128 w2 ++ quad 96 w1) cost s) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (body + 966) (baseFields link tx ptr len cap o v0 v1)
        (quad 160 w ++ (quad 128 w2 ++ quad 96 w1)) cost u ∧ u.regs 10 = o := by
  refine (h.shifted (b := body + 806) (c := body + 878) (i := 8) (off := 140) code (by steer 806)
    (Linked.slice code 806 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => (Filling p H sp g depth I start o (body + 894)
      ((240, 8, o + 160) :: (quad 140 w ++ (quad 8 w ++ (248, 8, o + 128) :: (256, 8, o + 96) ::
        bodyFields link tx ptr len cap o v0 v1))) (quad 128 w2 ++ quad 96 w1) cost u ∧
      u.regs 10 = o) ∧
      u.regs 8 = sp + word 140 ∧ u.regs 7 = o + word 160 ∧ u.regs 6 = sp + word 140 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
    rv_window text ex
    simp only [ht.stack, a0]
    refine ⟨ht.get (by decide), seatOne ht.seat code 240 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
    rv_until text ex 894
    simp only [ht.stack]
    exact ⟨_, .refl, ⟨⟨by dsimp only; decide, ht.stack, ht.thread, seat⟩, rfl⟩, rfl, rfl, rfl⟩
  refine aim.next fun t ⟨⟨ht, t10⟩, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 894 (by decide +kernel)) t8 t7 t6
    (fun f mem => .tail _ (List.mem_append_left _ mem)) (by decide) (of_decide_eq_true rfl)
    (by decide)).next fun u ⟨hu, keep⟩ => ?_
  exact ⟨u, .refl, (hu.forget (by simp +contextual) fun _ h => h).goto
    ⟨hu.pc.trans (by decide), hu.stack, hu.thread⟩ rfl,
    (keep 10 (by decide) (by decide) (by decide)).trans t10⟩

end BtcLean.Impl.ISA.RV64.SigHashes

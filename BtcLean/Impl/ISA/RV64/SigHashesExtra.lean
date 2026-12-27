import BtcLean.Impl.ISA.RV64.SigHashesDouble

/-!
  # The hashes for the Taproot rules in newTxSigHashes on RV64

  For an input with the Taproot rules newTxSigHashes compares the number of
  inputs with the number of spent outputs, looks at each spent output, and calls
  calcHashInputAmounts and calcHashInputScripts.

  Checked claims:
  * Without such an input the function goes to its return.
  * No spent output is absent, so the function does not return nil.
  * The hash of the amounts goes to offset 224 of the result, and the hash of
    the scripts goes to offset 192.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {w w1 : Nat → Word}
  {known : Fields}

/-- Without a Taproot input the function goes to its return. -/
theorem skipExtra (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1762)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r10 : s.regs 10 = o)
    (none : v1 &&& 0xff = 0) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (body + 1794)
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 10 = o := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 138) 1 = v1 &&& 0xff := h.know (138, 1, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, r10⟩

/-- The registers while the function looks at the output number `k`. -/
def Checking (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o : Word) (l known : Fields) (cost : Nat) (tx ptr len : Word) (k : Nat)
    (s : State) : Prop :=
  Filling p H sp g depth I start o (body + 1822) l known cost s ∧ s.regs 7 = len ∧
    s.regs 5 = tx ∧ s.regs 11 = ptr ∧ s.regs 6 = ptr + word (8 * k) ∧ s.regs 8 = word k

/-- With a Taproot input and one spent output for each input the function
starts to look at the outputs. -/
theorem startExtra (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1762)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (new : v1 &&& 0xff ≠ 0)
    (whole : Tx p I start tx) (count : readLE start (tx + 16) 8 = len) :
    CheckedArrives p s (Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1)
      known cost tx ptr len 0) := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 138) 1 = v1 &&& 0xff := h.know (138, 1, _) (by simp)
  have a1 : readLE s.mem (sp + 288) 8 = tx := h.know (288, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 304) 8 = len := h.know (304, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 296) 8 = ptr := h.know (296, 8, _) (by simp)
  obtain ⟨g0, a4⟩ := whole.field h.seat.locals.frame 16 (by decide) (by decide)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_right (by simpa using new)]
  rv_window text ex
  simp only [h.stack, a1, a2]
  erw [a4]
  refine ⟨h.get (by decide), g0, h.get (by decide), ?_⟩
  rw [ite_eq_right (by simpa using count.symm)]
  rv_until text ex 1822
  simp only [h.stack, a3]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl,
    rfl, rfl, (BitVec.add_zero _).symm, rfl⟩

/-- An output is there. -/
theorem checkTurn (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known cost
      tx ptr len k s) (few : len.toNat < 2 ^ 63) (lt : k < len.toNat)
    (cell : DataAccess p.readable (ptr + word (8 * k)) 8 ∧
      ∀ m, GoFrame p H ⟨sp, depth, 320⟩ g I start m →
        readLE m (ptr + word (8 * k)) 8 = readLE start (ptr + word (8 * k)) 8)
    (some : readLE start (ptr + word (8 * k)) 8 ≠ 0) :
    CheckedArrives p s (Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1)
      known cost tx ptr len (k + 1)) := by
  obtain ⟨h, r7, r5, r11, r6, r8⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [r7, r8, decide_eq_true_iff, Int.not_le, counter few lt.le]; exact lt)]
  rv_window text ex
  simp only [r6, cell.2 _ h.seat.locals.frame]
  refine ⟨cell.1, ?_⟩
  rw [ite_eq_left (by simpa using some)]
  rv_until text ex 1822
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, r7, r5, r11,
    congrArg (ptr + ·) (BitVec.ofNat_add (8 * k) 8).symm, by
      change s.regs 8 + 1 = _
      rw [r8]
      exact (BitVec.ofNat_add _ _).symm⟩

/-- After the last output the function asks for the hash of the amounts. -/
theorem checkEnd (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known cost
      tx ptr len k s) (all : word k = len) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64HashInputAmountsBase
        (bodyFields link tx ptr len cap o v0 v1) known cost u ∧ u.regs 1 = body + 1850 ∧
        u.regs 10 = tx ∧ u.regs 11 = ptr ∧ u.regs 12 = len := by
  obtain ⟨h, r7, r5, r11, r6, r8⟩ := h
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [r7, r8, all, decide_eq_true_iff])]
  rv_window text ex
  simp only [h.stack]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, r5, r11, r7⟩

/-- The hash of the amounts goes to its place, and the function asks for the hash of the scripts. -/
theorem moveAmounts (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1850)
      (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1) known cost s)
    (free : Avoid known [(192, 64)] 256) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o btcdRV64HashInputScriptsBase
        (bodyFields link tx ptr len cap o v0 v1) (quad 224 w ++ known) cost u ∧
        u.regs 1 = body + 2030 ∧ u.regs 10 = tx ∧ u.regs 11 = ptr ∧ u.regs 12 = len := by
  refine (h.shifted (b := body + 1860) (c := body + 1932) (i := 8) (off := 140) code
    (by steer 1860) (Linked.slice code 1860 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => Filling p H sp g depth I start o (body + 1946)
      (quad 140 w ++ (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1)) known cost u ∧
      u.regs 8 = sp + word 140 ∧ u.regs 7 = o + word 224 ∧ u.regs 6 = sp + word 140 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
    rv_until text ex 1946
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl, rfl, rfl⟩
  refine aim.next fun t ⟨ht, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 1946 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide)
    (avoidPart free (by decide) (by decide)) (by decide)).next fun t ⟨ht, _⟩ => ?_
  refine from_pc (ht.pc.trans (by decide : body + 1946 + 72 = body + 2018)) ?_
  have text := code.now ht.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE t.mem (sp + 288) 8 = tx := ht.know (288, 8, _) (by simp)
  have a1 : readLE t.mem (sp + 296) 8 = ptr := ht.know (296, 8, _) (by simp)
  have a2 : readLE t.mem (sp + 304) 8 = len := ht.know (304, 8, _) (by simp)
  rv_window text ex
  simp only [ht.stack, a0, a1, a2]
  exact ⟨ht.get (by decide), ht.get (by decide), ht.get (by decide), ht.get (by decide), _, .refl,
    (ht.forget (fun f mem => List.mem_append_right _ (List.mem_append_right _ mem))
      fun _ h => h).goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The hash of the scripts goes to its place. -/
theorem moveScripts (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 2030)
      (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1) (quad 224 w1 ++ known) cost s)
    (free : Avoid known [(192, 64)] 256) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (body + 1794)
        (bodyFields link tx ptr len cap o v0 v1) (quad 192 w ++ (quad 224 w1 ++ known)) cost u ∧
        u.regs 10 = o := by
  refine (h.shifted (b := body + 2040) (c := body + 2112) (i := 8) (off := 140) code
    (by steer 2040) (Linked.slice code 2040 (by decide +kernel))
    (fun f mem => List.mem_append_left _ mem) (of_decide_eq_true rfl)).next fun t ht => ?_
  have aim : CheckedArrives p t fun u => (Filling p H sp g depth I start o (body + 2126)
      (quad 140 w ++ (quad 8 w ++ bodyFields link tx ptr len cap o v0 v1))
      (quad 224 w1 ++ known) cost u ∧ u.regs 10 = o) ∧
      u.regs 8 = sp + word 140 ∧ u.regs 7 = o + word 192 ∧ u.regs 6 = sp + word 140 + 32 := by
    refine from_pc ht.pc ?_
    have text := code.now ht.seat.locals.frame
    have ex := code.1
    dsimp only at text ex
    have a0 : readLE t.mem (sp + 272) 8 = o := ht.know (272, 8, _) (by simp)
    rv_until text ex 2126
    simp only [ht.stack, a0]
    exact ⟨ht.get (by decide), _, .refl, ⟨ht.goto ⟨by dsimp only; decide, ht.stack, ht.thread⟩ rfl,
      rfl⟩, rfl, rfl, rfl⟩
  refine aim.next fun t ⟨⟨ht, t10⟩, t8, t7, t6⟩ => ?_
  refine (ht.filled (Linked.slice code 2126 (by decide +kernel)) t8 t7 t6
    (fun f mem => List.mem_append_left _ mem) (by decide)
    (avoidQuad (avoidPart free (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide)).next fun u ⟨hu, keep⟩ => ?_
  refine from_pc (hu.pc.trans (by decide : body + 2126 + 72 = body + 2198)) ?_
  have text := code.now hu.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 1794
  exact ⟨_, .refl, (hu.forget (fun f mem => List.mem_append_right _
    (List.mem_append_right _ mem)) fun _ h => h).goto
    ⟨by dsimp only; decide, hu.stack, hu.thread⟩ rfl,
    (keep 10 (by decide) (by decide) (by decide)).trans t10⟩

/-- The function returns the pointer to its result. -/
theorem bodyReturn (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
    (h : Filling p H sp g depth I start o (body + 1794)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r10 : s.regs 10 = o)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + word 280 ∧ u.regs 27 = g ∧
      u.regs 10 = o ∧ ObjectSeat writerAssert p H ⟨sp, depth, 320⟩ g I start bodyArea o 256 []
        known cost u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  have zero : sp + word 0 = sp := BitVec.add_zero _
  have back : readLE s.mem sp 8 = link := by
    have := h.know (0, 8, link) (by simp)
    rwa [zero] at this
  have get : DataAccess p.readable sp 8 := by
    have := h.get (q := word 0) (k := 8) (by decide)
    rwa [zero] at this
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, even, rfl, h.thread, r10, h.seat.forget (List.forall_mem_nil _) fun _ h => h⟩

end BtcLean.Impl.ISA.RV64.SigHashes

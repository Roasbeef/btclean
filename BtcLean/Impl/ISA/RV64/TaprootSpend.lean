import BtcLean.Impl.ISA.RV64.TaprootBuildRun

/-!
  # The key spend entry of btcd on RV64

  verifyTaprootKeySpend looks for the annex in the witness of the signed
  input, constructs a verifier and calls it. This module runs the instructions
  between its calls.

  Checked claims:
  * The function finds the annex exactly if the reference does.
  * It returns nil only after the verifier returned true.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

/-- The linked address of verifyTaprootKeySpend. -/
abbrev spend : Word := btcdRV64VerifyTaprootKeySpendBase

/-- The parts of the stack that the function may change. -/
def spendArea : List (Nat × Nat) := [(0, 160), (168, 104)]

variable {p : Permissions} {H : GoHeap} {S sp g link row b : Word} {D depth cost i : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {r : Nat → Word}
  {witness : List (List UInt8)} {bytes : List UInt8}

/-- The state of the function at one program counter. -/
abbrev InSpend := ReadyIn 272 spendArea

/-- The argument registers keep the values `r`. -/
def KeepsArgs (r r' : Nat → Word) : Prop := ∀ k, 8 ≤ k → k ≤ 20 → r' k = r k

/-- The prologue loads the input record and the number of its witness items. -/
theorem spendEnter (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend))
    (h : GoLocals writerAssert p H ⟨S, D, 112⟩ g I start start [(8, 104)] [] 0 s.mem)
    (deep : 288 ≤ D) (pc : s.pc = spend) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link)
    (tx : TxRead.Spans (fun x => p.readable x ∧ I x) start (s.regs 16))
    (lined : TxRead.Aligned start (s.regs 16))
    (index : s.regs 17 = word i ∧ i < TxRead.count start (s.regs 16 + 8))
    (witn : WitnessLast (fun x => p.readable x ∧ I x) start
      (TxRead.entry start (s.regs 16 + 8) i) witness) :
    CheckedArrives p s fun u =>
      InSpend p H (S - word 160) g (D - 160) I start start
        (if 2 ≤ witness.length then spend + 128 else spend + 118) [(0, 8, link)] 0 u ∧
        KeepsArgs s.regs u.regs ∧ u.regs 5 = TxRead.entry start (s.regs 16 + 8) i ∧
        u.regs 6 = word witness.length := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 160, D - 160, 272⟩ g I start start spendArea [] 0
      s.mem := h.deeper (k := 160) (by dsimp only; omega) rfl
  have base : S + -160 = S - word 160 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -32).toNat = S.toNat - 32 := by
    rw [show S + -32 = S - word 32 from (BitVec.sub_eq_add_neg _ _).symm]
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
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 192 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put (seat.forget fun _ => .tail _) code 232 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  have seat := seat.forget (l' := [(0, 8, link)]) fun _ => .tail _
  have f1 := field tx.header lined.header 8 8 (by decide) (.inr rfl) rfl
  have f2 := field tx.header lined.header 16 8 (by decide) (.inr rfl) rfl
  have cell := field tx.ins lined.ins (8 * i) 8 (by omega) (.inr rfl) (by omega)
  have record := tx.input i index.2
  have f3 := field record (lined.input i index.2) 72 8 (by decide) (.inr rfl) rfl
  have small : i < 2 ^ 64 := by have := tx.ins.1; omega
  have shift : (word i <<< 3 : Word) = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have r1 : readLE m4 (s.regs 16 + 8) 8 = readLE start (s.regs 16 + 8) 8 := seat.frame.read f1.2
  have r2 : readLE m4 (s.regs 16 + 16) 8 = word (TxRead.count start (s.regs 16 + 8)) := by
    rw [show readLE m4 (s.regs 16 + 16) 8 = _ from seat.frame.read f2.2, TxRead.count,
      BitVec.add_assoc]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have r3 : readLE m4 (readLE start (s.regs 16 + 8) 8 + word (8 * i)) 8 =
      TxRead.entry start (s.regs 16 + 8) i := seat.frame.read cell.2
  have r4 : readLE m4 (TxRead.entry start (s.regs 16 + 8) i + 72) 8 = word witness.length :=
    (seat.frame.read f3.2).trans witn.count
  rv_window text ex
  simp only [r2, index.1]
  refine ⟨f2.1, ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_iff, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := tx.ins.1
    omega)]
  rv_window text ex
  simp only [r1, index.1, shift, r3, r4]
  refine ⟨f1.1, cell.1, f3.1, ?_⟩
  refine ⟨_, .refl, ⟨?_, rfl, thread, seat⟩, ?_, rfl, rfl⟩
  · have two : BitVec.toInt (2 : Word) = 2 := by decide
    have size : BitVec.toInt (word witness.length) = witness.length := by
      have := witn.fits
      have num : (word witness.length).toNat = witness.length := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), num]
    dsimp only
    rw [two, size]
    by_cases le : 2 ≤ witness.length
    · rw [ite_eq_left (by simpa using le), ite_eq_left le]
      decide
    rw [ite_eq_right (by simpa using le), ite_eq_right le]
    decide
  intro k low high
  interval_cases k <;> rfl

/-- The function calls the constructor with its own arguments `r` and an
optional annex. -/
def Asks (P : Word → Prop) (m : Memory) (r r' : Nat → Word) (annex : Option (List UInt8)) : Prop :=
  r' 1 = spend + 206 ∧ (∀ k, 8 ≤ k → k ≤ 18 → r' k = r k) ∧ r' 19 = r 20 ∧ r' 20 = r 19 ∧
    AnnexReg P m (r' 21) (r' 22) (r' 23) annex

/-- Without an annex the function passes a nil slice. -/
theorem spendClear {P : Word → Prop} (h : InSpend p H sp g depth I start start b l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend))
    (at_ : b = spend + 118 ∨ b = spend + 174 ∨ b = spend + 184) (args : KeepsArgs r s.regs) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start build l cost u ∧ Asks P start r u.regs none := by
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rcases at_ with rfl | rfl | rfl
  all_goals
    refine from_pc h.pc ?_
    rv_window text ex
    try rv_window text ex
    refine ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩,
      by change _ + _ = _; decide, ?_, args 20 (by decide) (by decide),
      args 19 (by decide) (by decide), rfl⟩
    intro k low high
    rw [← args k low (by omega)]
    interval_cases k <;> rfl

/-- The offset of the last item header. -/
private theorem last_shift {n : Nat} (two : 2 ≤ n) (fits : 24 * n < 2 ^ 63) :
    (24 * word n + -24 : Word) = word (24 * n - 24) := by
  have num : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have prod : (24 * word n : Word).toNat = 24 * n := by
    rw [BitVec.toNat_mul, num]
    change 24 * n % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.add_neg_eq_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (prod.symm ▸ (by change 24 ≤ 24 * n; omega))), prod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- With two or more items the function loads the length of the last one. -/
theorem spendItem (h : InSpend p H sp g depth I start start (spend + 128) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend)) (args : KeepsArgs r s.regs)
    (five : s.regs 5 = row) (six : s.regs 6 = word witness.length)
    (record : Span (fun x => p.readable x ∧ I x) row 96) (align : row.toNat % 8 = 0)
    (witn : WitnessLast (fun x => p.readable x ∧ I x) start row witness)
    (two : 2 ≤ witness.length) (last : witness.getLast? = some bytes) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (if bytes = [] then spend + 184 else spend + 150) l
        cost u ∧ KeepsArgs r u.regs ∧ u.regs 5 = lastItem start row witness ∧
        u.regs 6 = word bytes.length := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have f0 := field record align 64 8 (by decide) (.inr rfl) rfl
  have r0 : readLE s.mem (row + 64) 8 = readLE start (row + 64) 8 := frame.read f0.2
  have fits := witn.fits
  have place : readLE start (row + 64) 8 + (24 * word witness.length + -24) =
      lastItem start row witness := by rw [last_shift two fits, lastItem]
  have eight : readLE start (row + 64) 8 + (24 * word witness.length + (-24 + 8)) =
      lastItem start row witness + 8 := by
    rw [← place, BitVec.add_assoc, BitVec.add_assoc (24 * word witness.length)]
  have item := witn.item bytes two last
  have f1 := field (witn.header two) (witn.aligned two) 8 8 (by decide) (.inr rfl) rfl
  generalize lastItem start row witness = a at *
  have r1 : readLE s.mem (a + 8) 8 = word bytes.length := (frame.read f1.2).trans item.size
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := item.room; have := (readLE start (a + 16) 8).isLt; omega)
  rv_window text ex
  simp only [five, six, r0, eight, r1, place]
  refine ⟨f0.1, f1.1, _, .refl, ⟨?_, h.stack, h.thread, h.locals⟩, ?_, rfl, rfl⟩
  · dsimp only
    by_cases empty : bytes = []
    · rw [ite_eq_left empty, empty]
      decide
    rw [ite_eq_right empty, ite_eq_right (by
      rw [beq_iff_eq]
      exact fun eq => empty (List.length_eq_zero_iff.mp (by
        have := congrArg BitVec.toNat eq
        rwa [small] at this)))]
    decide
  intro k low high
  rw [← args k low high]
  interval_cases k <;> rfl

/-- The first byte of the last item decides whether it is an annex. -/
theorem spendTag {a : Word} (h : InSpend p H sp g depth I start start (spend + 150) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend)) (args : KeepsArgs r s.regs)
    (five : s.regs 5 = a) (six : s.regs 6 = word bytes.length) (lined : a.toNat % 8 = 0)
    (header : Span (fun x => p.readable x ∧ I x) a 24)
    (item : SliceAt (fun x => p.readable x ∧ I x) start a bytes) (pos : 0 < bytes.length)
    (place : readLE start a 8 ≠ 0) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start build l cost u ∧
        Asks (fun x => p.readable x ∧ I x) start r u.regs
          (if bytes[0] = Script.Taproot.annexTag then some bytes else none) := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have f2 := field header lined 16 8 (by decide) (.inr rfl) rfl
  have f3 := field header lined 0 8 (by decide) (.inr rfl) rfl
  rw [show a + word 0 = a from BitVec.add_zero _] at f3
  have slice : SliceReg (fun x => p.readable x ∧ I x) start (readLE start a 8) (word bytes.length)
      (readLE start (a + 16) 8) bytes := ⟨rfl, item.room, item.span, item.bytes⟩
  have zero : readLE start a 8 + word 0 = readLE start a 8 := BitVec.add_zero _
  have tag : readLE s.mem (readLE start a 8) 1 = bytes[0].toBitVec.zeroExtend 64 := by
    have cell := slice.byte 0 pos
    have same := frame.same (readLE start a 8 + word 0) (item.span.2 0 pos).2
    rw [zero] at cell same
    rw [show readLE s.mem (readLE start a 8) 1 = (s.mem (readLE start a 8)).zeroExtend 64 by
      simp [readLE], same, cell]
  have access : DataAccess p.readable (readLE start a 8) 1 :=
    ⟨Nat.mod_one _, by simpa [word] using (item.span.field 0 1 pos).mono fun _ h => h.1⟩
  have r3 : readLE s.mem a 8 = readLE start a 8 := frame.read f3.2
  have r2 : readLE s.mem (a + 16) 8 = readLE start (a + 16) 8 := frame.read f2.2
  rv_window text ex
  simp only [five, r3, tag]
  refine ⟨f3.1, access, ?_⟩
  by_cases marked : bytes[0] = Script.Taproot.annexTag
  · rw [ite_eq_right (by rw [marked]; decide), ite_eq_left marked]
    rv_window text ex
    simp only [five, r2]
    refine ⟨f2.1, ?_⟩
    rv_window text ex
    refine ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩,
      by change _ + _ = _; decide, fun k low high => ?_, args 20 (by decide) (by decide),
      args 19 (by decide) (by decide), place, by
        rw [← six] at slice
        exact slice⟩
    rw [← args k low (by omega)]
    interval_cases k <;> rfl
  rw [ite_eq_left (by
    rw [bne_iff_ne]
    intro eq
    refine marked (UInt8.toBitVec_inj.mp ?_)
    have := congrArg (BitVec.truncate 8) eq
    simpa [Script.Taproot.annexTag] using this.symm), ite_eq_right marked]
  refine spendClear ⟨rfl, h.stack, h.thread, h.locals⟩ code (.inr (.inl rfl)) fun k low high => ?_
  rw [← args k low high]
  interval_cases k <;> rfl

/-- An error of the constructor is the error of the function. -/
theorem spendFail (h : InSpend p H sp g depth I start start (spend + 206) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend)) (error : s.regs 11 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 160 ∧ t.regs 27 = g ∧
      t.regs 10 ≠ 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, error, trivial⟩

/-- Without an error the function calls the Verify method. -/
theorem spendVerify (h : InSpend p H sp g depth I start start (spend + 206) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend)) (good : s.regs 11 = 0) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start method l cost u ∧ u.regs 1 = spend + 214 ∧
        u.regs 10 = s.regs 10 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by rw [good]; decide)]
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- A valid signature leaves the function without an error. -/
theorem spendGood (h : InSpend p H sp g depth I start start (spend + 214) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend))
    (valid : s.regs 10 &&& 0xff = 1) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 160 ∧ t.regs 27 = g ∧
      t.regs 10 = 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_right (by rw [valid]; decide)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- For a signature that is not valid the function builds an error. -/
theorem spendError (h : InSpend p H sp g depth I start start (spend + 214) [(0, 8, link)] cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend))
    (invalid : s.regs 10 &&& 0xff = 0) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start btcdRV64ConvTTrampolineBase [(0, 8, link)] cost u ∧
        u.regs 1 = spend + 258 ∧ u.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        u.regs 11 = sp + word 136 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by rw [invalid]; decide)]
  rv_window text ex
  simp only [h.stack]
  refine put seat code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put (seat.forget fun _ => .tail _) code 144 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put (seat.forget fun _ => .tail _) code 152 8 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun _ => .tail _⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, congrArg (· + word 136) h.stack⟩

/-- The error leaves the function. -/
theorem spendLeave (h : InSpend p H sp g depth I start start (spend + 258) l cost s)
    (code : Linked p I start (spend, btcdRV64VerifyTaprootKeySpend))
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 160 ∧ t.regs 27 = g ∧
      t.regs 10 ≠ 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, by simp⟩

end BtcLean.Impl.ISA.RV64.Taproot

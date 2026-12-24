import BtcLean.Impl.ISA.X86.TaprootBuildRun

/-!
  # The Taproot key spend entry of btcd on x86-64

  verifyTaprootKeySpend looks for an annex in the witness of the input,
  constructs a verifier and calls its Verify method. This module runs the
  instructions between its calls.

  Checked claims:
  * The function passes the last witness item exactly if it is an annex.
  * It returns nil exactly after a verdict of true.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of verifyTaprootKeySpend. -/
abbrev spend : Word := btcdAMD64VerifyTaprootKeySpendBase

/-- The parts of the stack that the function may change. -/
def spendArea : List (Nat × Nat) := [(0, 168), (200, 72)]

/-- The table of spent outputs and the signature cache, which the caller
passes on the stack. -/
abbrev handed (w : Nat → Word) : Fields := [(0, 8, w 0), (8, 8, w 1), (16, 8, w 2), (24, 8, w 3)]

/-- The return address and the same words in the frame of the function. -/
abbrev holding (link : Word) (w : Nat → Word) : Fields :=
  [(160, 8, link), (168, 8, w 0), (176, 8, w 1), (184, 8, w 2), (192, 8, w 3)]

variable {p : Permissions} {H : GoHeap} {S sp g link row b : Word} {D depth cost i : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {l : Fields} {r w : Nat → Word}
  {witness : List (List UInt8)} {bytes : List UInt8} {annex : Option (List UInt8)}

/-- The state of the function with one control state. -/
abbrev InSpend := ReadyIn 272 spendArea

/-- The argument registers keep the values `r`. -/
def KeepsArgs (r r' : Nat → Word) : Prop := ∀ k ∈ [0, 1, 3, 6, 7, 8, 9, 10, 11], r' k = r k

/-- The nine registers one by one. -/
private theorem keepsArgs {r r' : Nat → Word} (h : r' 0 = r 0 ∧ r' 1 = r 1 ∧ r' 3 = r 3 ∧
    r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 ∧ r' 11 = r 11) :
    KeepsArgs r r' := by
  simpa [KeepsArgs] using h

/-- Two steps keep the arguments. -/
private theorem KeepsArgs.trans {r r' r'' : Nat → Word} (h : KeepsArgs r r')
    (k : KeepsArgs r' r'') : KeepsArgs r r'' := fun j mem => (k j mem).trans (h j mem)

/-- The offset of an entry in the table of inputs. -/
private theorem entry_shift (i : Nat) : (word i <<< 3 : Word) = word (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The prologue loads the input record and the number of its witness items. -/
theorem spendEnter (user : Canonical p)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend))
    (h : GoLocals writerAssert p H ⟨S, D, 104⟩ g I start start [(32, 72)] (handed w) 0 s.mem)
    (deep : 176 ≤ D) (call : Calls spend link S g s)
    (tx : TxRead.Spans (fun x => p.readable x ∧ I x) start (s.regs 9))
    (index : s.regs 10 = word i ∧ i < TxRead.count start (s.regs 9 + 8))
    (witn : WitnessLast (fun x => p.readable x ∧ I x) start
      (TxRead.entry start (s.regs 9 + 8) i) witness) :
    CheckedArrives p s fun u =>
      InSpend p H (S - word 168) g (D - 168) I start start
        (Runs (if 2 ≤ witness.length then spend + 83 else spend + 73) (S - word 168) g)
        (holding link w) 0 u ∧
        KeepsArgs s.regs u.regs ∧ u.regs 2 = TxRead.entry start (s.regs 9 + 8) i ∧
        u.regs 12 = word witness.length := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -32).toNat = S.toNat - 40 := by
    rw [show S - 8 + -32 = S - word 40 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 168 + word 152 := by simp only [word]; bv_decide
  have base : S - word 168 + word 152 - 152 = S - word 168 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 168, D - 168, 272⟩ g I start start spendArea
      (holding link w) 0 s.mem := opened call h 168 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := holding link w) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := holding link w) fun _ => .tail _
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have seat := seat.forget (l' := holding link w) fun _ => .tail _
  have f1 := field user tx.header 8 8 (by decide)
  have f2 := field user tx.header 16 8 (by decide)
  have cell := field user tx.ins (8 * i) 8 (by omega)
  have record := tx.input i index.2
  have f3 := field user record 72 8 (by decide)
  have small : i < 2 ^ 64 := by have := tx.ins.1; omega
  have r1 : readLE m2 (s.regs 9 + 8) 8 = readLE start (s.regs 9 + 8) 8 := seat.frame.read f1.2
  have r2 : readLE m2 (s.regs 9 + 16) 8 = word (TxRead.count start (s.regs 9 + 8)) := by
    rw [show readLE m2 (s.regs 9 + 16) 8 = _ from seat.frame.read f2.2, TxRead.count,
      BitVec.add_assoc]
    exact ((BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)).symm
  have r3 : readLE m2 (readLE start (s.regs 9 + 8) 8 + word (8 * i)) 8 =
      TxRead.entry start (s.regs 9 + 8) i := seat.frame.read cell.2
  have r4 : readLE m2 (TxRead.entry start (s.regs 9 + 8) i + 72) 8 = word witness.length :=
    (seat.frame.read f3.2).trans witn.count
  x86_block text
  simp only [zeroAdd, r2, index.1]
  refine ⟨f2.1, ?_⟩
  rw [ite_eq_right (by
    have := tx.ins.1
    have num : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have num' : (word (TxRead.count start (s.regs 9 + 8))).toNat = _ :=
      Nat.mod_eq_of_lt (by omega)
    rw [num, num']
    simpa using index.2)]
  x86_block text
  simp only [zeroAdd, addZero, r1, index.1, entry_shift, r3, r4]
  have at_ : ∀ q : Word, (if decide (BitVec.toInt 2 ≤ BitVec.toInt (word witness.length)) = true
      then q + 83 else q + 73) = if 2 ≤ witness.length then q + 83 else q + 73 := fun q => by
    have two : BitVec.toInt (2 : Word) = 2 := by decide
    have size : BitVec.toInt (word witness.length) = witness.length := by
      have := witn.fits
      have num : (word witness.length).toNat = witness.length := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), num]
    rw [two, size]
    simp
  refine ⟨f1.1, cell.1, f3.1, ?_⟩
  refine ⟨by dsimp only; split <;> decide, _, .refl,
    ⟨⟨at_ spend, rfl, run.thread, run.low, run.high⟩, seat⟩,
    keepsArgs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Without an annex the function clears the three registers of its slice. -/
theorem spendClear {P : Word → Prop} (h : InSpend p H sp g depth I start start (Runs b sp g) l
      cost s) (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend))
    (at_ : b = spend + 73 ∨ b = spend + 116 ∨ b = spend + 126) (args : KeepsArgs r s.regs) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (Runs (spend + 134) sp g) l cost u ∧
        KeepsArgs r u.regs ∧ AnnexReg P start (u.regs 2) (u.regs 13) (u.regs 15) none := by
  have text := code.now h.locals.frame
  have ex := code.1
  have run := h.run
  dsimp only at text ex
  rcases at_ with rfl | rfl | rfl
  all_goals
    refine from_pc run.pc ?_
    x86_block text 134
    refine ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by change _ + _ = _; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
      args.trans (keepsArgs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩

/-- The offset of the last item header. -/
private theorem last_shift {n : Nat} (two : 2 ≤ n) (fits : 24 * n < 2 ^ 63) :
    ((word n + word n <<< 1) <<< 3 + -24 : Word) = word (24 * n - 24) := by
  have num : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have prod : ((word n + word n <<< 1) <<< 3 : Word) = 24 * word n := by
    generalize word n = x
    bv_decide
  have size : (24 * word n : Word).toNat = 24 * n := by
    rw [BitVec.toNat_mul, num]
    change 24 * n % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [prod, BitVec.add_neg_eq_sub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (size.symm ▸ (by change 24 ≤ 24 * n; omega))), size]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- With two or more items the function loads the header of the last one. -/
theorem spendItem (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 83) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend)) (args : KeepsArgs r s.regs)
    (two' : s.regs 2 = row) (twelve : s.regs 12 = word witness.length)
    (record : Span (fun x => p.readable x ∧ I x) row 96)
    (witn : WitnessLast (fun x => p.readable x ∧ I x) start row witness)
    (two : 2 ≤ witness.length) (last : witness.getLast? = some bytes) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start
        (Runs (if bytes = [] then spend + 126 else spend + 111) sp g) l cost u ∧
        KeepsArgs r u.regs ∧ u.regs 2 = readLE start (lastItem start row witness) 8 ∧
        u.regs 13 = word bytes.length ∧
        u.regs 15 = readLE start (lastItem start row witness + 16) 8 := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have f0 := field user record 64 8 (by decide)
  have r0 : readLE s.mem (row + 64) 8 = readLE start (row + 64) 8 := frame.read f0.2
  have fits := witn.fits
  have h24 : readLE start (row + 64) 8 + ((word witness.length + word witness.length <<< 1) <<< 3
      + -24) = lastItem start row witness := by rw [last_shift two fits, lastItem]
  have h16 : readLE start (row + 64) 8 + ((word witness.length + word witness.length <<< 1) <<< 3
      + -16) = lastItem start row witness + 8 := by
    rw [← h24]
    generalize (word witness.length + word witness.length <<< 1) <<< 3 = x
    bv_decide
  have h8 : readLE start (row + 64) 8 + ((word witness.length + word witness.length <<< 1) <<< 3
      + -8) = lastItem start row witness + 16 := by
    rw [← h24]
    generalize (word witness.length + word witness.length <<< 1) <<< 3 = x
    bv_decide
  have item := witn.item bytes two last
  have f1 := field user (witn.header two) 8 8 (by decide)
  have f2 := field user (witn.header two) 16 8 (by decide)
  have f3 := field user (witn.header two) 0 8 (by decide)
  rw [show ∀ a : Word, a + word 0 = a from fun a => BitVec.add_zero a] at f3
  generalize lastItem start row witness = a at *
  have r1 : readLE s.mem (a + 8) 8 = word bytes.length := (frame.read f1.2).trans item.size
  have r2 : readLE s.mem (a + 16) 8 = readLE start (a + 16) 8 := frame.read f2.2
  have r3 : readLE s.mem a 8 = readLE start a 8 := frame.read f3.2
  have small : (word bytes.length).toNat = bytes.length :=
    Nat.mod_eq_of_lt (by have := item.room; have := (readLE start (a + 16) 8).isLt; omega)
  x86_block text
  simp only [zeroAdd, addZero, two', twelve, r0, h24, h16, h8, r1, r2, r3]
  refine ⟨f0.1, f1.1, f2.1, f3.1, ?_⟩
  by_cases empty : bytes = []
  · rw [ite_eq_left (by rw [empty]; decide), ite_eq_left empty]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by change _ + _ = _; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
      args.trans (keepsArgs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl, rfl, rfl⟩
  rw [ite_eq_right (by
    rw [beq_iff_eq]
    exact fun eq => empty (List.length_eq_zero_iff.mp (by
      have := congrArg BitVec.toNat eq
      rwa [small] at this))), ite_eq_right empty]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by change _ + _ = _; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
    args.trans (keepsArgs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl, rfl, rfl⟩

/-- The first byte of the last item decides whether it is an annex. -/
theorem spendTag {a : Word} (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 111) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend)) (args : KeepsArgs r s.regs)
    (at_ : s.regs 2 = readLE start a 8) (len : s.regs 13 = word bytes.length)
    (cap : s.regs 15 = readLE start (a + 16) 8)
    (item : SliceAt (fun x => p.readable x ∧ I x) start a bytes) (pos : 0 < bytes.length)
    (place : readLE start a 8 ≠ 0) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (Runs (spend + 134) sp g) l cost u ∧
        KeepsArgs r u.regs ∧
        AnnexReg (fun x => p.readable x ∧ I x) start (u.regs 2) (u.regs 13) (u.regs 15)
          (if bytes[0] = Script.Taproot.annexTag then some bytes else none) := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have slice : SliceReg (fun x => p.readable x ∧ I x) start (s.regs 2) (s.regs 13) (s.regs 15)
      bytes := by
    rw [at_, len, cap]
    exact ⟨rfl, item.room, item.span, item.bytes⟩
  have zero : s.regs 2 + word 0 = s.regs 2 := BitVec.add_zero _
  have tag : readLE s.mem (s.regs 2) 1 = bytes[0].toBitVec.zeroExtend 64 := by
    have cell := slice.byte 0 pos
    have same := frame.same (s.regs 2 + word 0) (slice.span.2 0 pos).2
    rw [zero] at cell same
    rw [show readLE s.mem (s.regs 2) 1 = (s.mem (s.regs 2)).zeroExtend 64 by simp [readLE], same,
      cell]
  have access : UserSpan p.readable (s.regs 2) 1 :=
    user.read (by simpa [word] using (slice.span.field 0 1 pos).mono fun _ h => h.1)
  x86_block text
  simp only [zeroAdd, addZero, tag]
  refine ⟨access, ?_⟩
  by_cases marked : bytes[0] = Script.Taproot.annexTag
  · rw [ite_eq_left (by rw [marked]; decide), ite_eq_left marked]
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨⟨by change _ + _ = _; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩,
      args, at_ ▸ place, slice⟩
  rw [ite_eq_right (by
    rw [beq_iff_eq]
    refine fun eq => marked (UInt8.toBitVec_inj.mp ?_)
    change bytes[0].toBitVec = 80
    bv_decide), ite_eq_right marked]
  exact spendClear ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, h.locals⟩ code
    (.inr (.inl (by change _ + _ = _; decide))) args

/-- The words that the function passes on the stack. -/
def pushes (r w : Nat → Word) (ptr len cap : Word) : Nat → Word
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => r 11
  | 4 => ptr
  | 5 => len
  | 6 => cap
  | _ => 0

/-- The function passes its own arguments and the annex to the constructor. -/
theorem spendPush (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 134) sp g) (holding link w) cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend)) (args : KeepsArgs r s.regs)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (Calls build (spend + 205) sp g)
        (stacked (pushes r w (s.regs 2) (s.regs 13) (s.regs 15)) ++ holding link w) cost u ∧
        (∀ k ∈ [0, 1, 3, 6, 7, 8, 9, 10], u.regs k = r k) ∧ u.regs 11 = w 3 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have w0 : readLE s.mem (sp + 168) 8 = w 0 :=
    seat.holds (168, 8, w 0) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, w0]
  refine ⟨h.get user (by decide), put user seat code 0 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have w1 : readLE m0 (sp + 176) 8 = w 1 :=
    seat.holds (176, 8, w 1) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, w1]
  refine ⟨h.get user (by decide), put user seat code 8 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have w2 : readLE m1 (sp + 184) 8 = w 2 :=
    seat.holds (184, 8, w 2) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, w2]
  refine ⟨h.get user (by decide), put user seat code 16 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack, args 11 (by decide)]
  refine put user seat code 24 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 32 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 40 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  have w3 : readLE m6 (sp + 192) 8 = w 3 := seat.holds (192, 8, w 3) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, w3]
  have seat := seat.forget (l' := stacked (pushes r w (s.regs 2) (s.regs 13) (s.regs 15)) ++
    holding link w) fun f mem => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, pushes] at mem ⊢
      tauto
  refine ⟨h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m6) (enters% run) (by decide), by exact seat.called deep⟩, fun k mem => ?_, rfl⟩
  rw [← args k (List.mem_append_left [11] mem)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- An error of the constructor is the error of the function. -/
theorem spendFail (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 205) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend)) (error : s.regs 3 ≠ 0)
    (at_ : (160, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 168) g t ∧ t.regs 0 ≠ 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 160) 8 = link := h.know (160, 8, _) at_
  x86_block text
  rw [ite_eq_left (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 152) (by decide), h.get user (q := 160) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩, error⟩

/-- Without an error the function calls the Verify method. -/
theorem spendVerify (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 205) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend)) (good : s.regs 3 = 0)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (Calls method (spend + 215) sp g) l cost u ∧
        u.regs 0 = s.regs 0 ∧ u.mem = storeLE 8 s.mem (sp - 8) (spend + 215) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by rw [good]; decide)]
  x86_block text
  simp only [run.stack]
  exact ⟨below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    h.call deep (enters% run) (by decide), rfl, congrArg (storeLE _ _ _) (by decide)⟩

/-- A valid signature leaves the function without an error. -/
theorem spendGood (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 215) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend))
    (valid : s.regs 0 &&& 0xff = 1) (at_ : (160, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 168) g t ∧ t.regs 0 = 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 160) 8 = link := h.know (160, 8, _) at_
  x86_block text
  rw [ite_eq_right (by
    simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
    bv_decide)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 152) (by decide), h.get user (q := 160) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

/-- For a signature that is not valid the function builds an error. -/
theorem spendError (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 215) sp g) [(160, 8, link)] cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend))
    (invalid : s.regs 0 &&& 0xff = 0) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InSpend p H sp g depth I start start (Calls btcdAMD64ConvTBase (spend + 273) sp g)
        [(160, 8, link)] cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 128 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by
    simp only [beq_iff_eq]
    bv_decide)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 128 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := [(160, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, run.stack]
  refine putPair user seat code 136 (of_decide_eq_true rfl) (by decide) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m1) (enters% run) (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide, rfl⟩

/-- The error leaves the function. -/
theorem spendLeave (user : Canonical p)
    (h : InSpend p H sp g depth I start start (Runs (spend + 273) sp g) l cost s)
    (code : Linked p I start (spend, btcdAMD64VerifyTaprootKeySpend))
    (at_ : (160, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + 168) g t ∧ t.regs 0 ≠ 0 ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 160) 8 = link := h.know (160, 8, _) at_
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 152) (by decide), h.get user (q := 160) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Taproot

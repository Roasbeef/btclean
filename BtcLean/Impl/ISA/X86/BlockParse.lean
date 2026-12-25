import BtcLean.Impl.ISA.X86.RootHash

/-!
  # The blocks of btcd's control block parser on x86-64

  parseControlBlockFields checks the length of a control block, takes the
  first byte apart and parses the internal key. It returns the structure of
  its fields in registers and the error in the stack frame of the caller.

  Checked claims:
  * The function reaches the key parser exactly for the lengths that BIP341
    allows.
  * For every wrong length the function builds an error.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def blockArea : List (Nat × Nat) := [(0, 152), (152, 40)]

/-- The linked address of the function. -/
abbrev block : Word := btcdAMD64ParseControlBlockFieldsBase

/-- The state of the function in its frame. -/
abbrev InBlock := ReadyIn 192 blockArea

/-- The words that the function saves before it parses the key. -/
abbrev blockFields (link ptr cap first : Word) (n : Nat) : Fields :=
  [(31, 1, first), (32, 8, cap + -1), (104, 8, ptr + 1), (168, 8, ptr), (184, 8, cap),
    (40, 8, word n), (144, 8, link)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr cap : Word} {D depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The compiled address form of a difference. -/
private theorem rest_same (x : Word) : (0 + (x + (0 + -33)) : Word) = x + -33 := by bv_decide

/-- Clear the structure with four vector moves. The last two overlap. -/
macro "block_wipe " user:ident seat:ident code:ident text:ident : tactic =>
  `(tactic|
    (simp only [zeroAdd]
     refine putWordsAt $user $seat $code 48 (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide) fun m $seat $text => ?_
     replace $seat := ($seat).forget fun _ mem => .tail _ (.tail _ mem)
     x86_block $text
     simp only [zeroAdd]
     refine putWordsAt $user $seat $code 64 (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide) fun m $seat $text => ?_
     replace $seat := ($seat).forget fun _ mem => .tail _ (.tail _ mem)
     x86_block $text
     simp only [zeroAdd]
     refine putWordsAt $user $seat $code 80 (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide) fun m $seat $text => ?_
     replace $seat := ($seat).forget fun _ mem => .tail _ (.tail _ mem)
     x86_block $text
     simp only [zeroAdd]
     refine putWordsAt $user $seat $code 88 (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide) fun m $seat $text => ?_
     replace $seat := ($seat).forget fun _ mem => .tail _ (.tail _ mem)))

/-- The prologue saves the pointer and clears the structure. -/
theorem blockEnter (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : GoLocals writerAssert p H ⟨S, D, 40⟩ g I start start [(0, 40)] [] 0 s.mem)
    (deep : 160 ≤ D) (call : Calls block link S g s) :
    CheckedArrives p s fun u =>
      InBlock p H (S - word 152) g (D - 152) I start start (Runs (block + 64) (S - word 152) g)
        [(144, 8, link)] 0 u ∧ u.regs 2 = S - word 152 + word 48 ∧ u.regs 0 = s.regs 0 ∧
        u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -16).toNat = S.toNat - 24 := by
    rw [show S - 8 + -16 = S - word 24 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 152 + word 136 := by simp only [word]; bv_decide
  have base : S - word 152 + word 136 - 136 = S - word 152 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 152, D - 152, 192⟩ g I start start blockArea
      [(144, 8, link)] 0 s.mem := opened call h 152 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 136 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(144, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  replace seat := seat.forget (l' := [(144, 8, link)]) fun _ => .tail _
  x86_block text
  block_wipe user seat code text
  x86_block text 64
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, seat⟩, rfl, rfl, rfl, rfl⟩

/-- A block with fewer than 33 bytes. -/
theorem blockShort
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 64) sp g) l cost s)
    (size : s.regs 3 = word n) (small : n < 2 ^ 63) (short : n < 33) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (Runs (block + 715) sp g) l cost u ∧
        u.regs 2 = s.regs 2 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by
    rw [size, decide_eq_true_iff, small_int small, show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl⟩

/-- A block with more than 128 nodes. -/
theorem blockLong
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 64) sp g) l cost s)
    (size : s.regs 3 = word n) (small : n < 2 ^ 63) (long : 4129 < n) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (Runs (block + 568) sp g) l cost u ∧
        u.regs 2 = s.regs 2 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int small, show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  x86_block text
  rw [ite_eq_left (by
    rw [size, decide_eq_true_iff, small_int small,
      show BitVec.toInt (4129 : Word) = 4129 by decide]
    omega)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl⟩

/-- A block whose path is not a list of nodes. -/
theorem blockOdd
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 64) sp g) l cost s)
    (size : s.regs 3 = word n) (range : 33 ≤ n ∧ n ≤ 4129) (odd : (n - 33) % 32 ≠ 0) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (Runs (block + 421) sp g) l cost u ∧
        u.regs 2 = s.regs 2 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  x86_block text
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (4129 : Word) = 4129 by decide]
    omega)]
  x86_block text
  have off : (0 + (s.regs 3 + (0 + -33)) : Word) = word (n - 33) := by
    rw [size, rest_same, rest_word range.1]
  rw [off, rest_low, ite_eq_left (by
    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, show BitVec.toNat (0 : Word) = 0 from rfl] at this
    omega)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, h.locals⟩, rfl⟩

/-- For a valid length the function parses the internal key. -/
theorem blockKey (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 64) sp g) [(144, 8, link)] cost s)
    (deep : 8 ≤ depth) (args : s.regs 0 = ptr ∧ s.regs 3 = word (33 + 32 * n) ∧ s.regs 1 = cap)
    (small : n ≤ 128) (read : Span (fun x => p.readable x ∧ I x) ptr 1) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first
        (Calls btcdAMD64SchnorrParsePubKeyBase (block + 168) sp g)
        (blockFields link ptr cap (readLE start ptr 1) (32 * n)) cost u ∧
        u.regs 0 = ptr + 1 ∧ u.regs 3 = 32 ∧ u.regs 1 = cap + -1 := by
  obtain ⟨a0, size, a1⟩ := args
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  x86_block text
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (4129 : Word) = 4129 by decide]
    omega)]
  x86_block text
  have off : (0 + (s.regs 3 + (0 + -33)) : Word) = word (32 * n) := by
    rw [size, rest_same, rest_word (by omega), Nat.add_sub_cancel_left]
  rw [off, rest_low, ite_eq_right (by rw [Nat.mul_mod_right]; decide)]
  have seat := h.locals
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 40 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put (x := cap + -1) user seat code 32 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans (by rw [a1]; exact BitVec.sub_eq_add_neg _ _))
    fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a0]
  rw [seat.frame.read (read.mono fun _ h => h.2)]
  refine ⟨user.read (read.mono fun _ h => h.1), ?_⟩
  refine put (x := readLE start ptr 1) user seat code 31 1 (of_decide_eq_true rfl) (by decide)
    (fun q => (read_low q _ _).trans ?_) fun m5 seat text => ?_
  · simp only [readLE]
    generalize start _ = b
    bv_decide
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by rw [a0]; exact fun _ mem => mem)) deep (enters% run) (by decide), rfl,
    rfl, by change s.regs 1 - 1 = _; rw [a1]; exact BitVec.sub_eq_add_neg _ _⟩

/-- The three places at which the function builds an error, each with the end
of its branch. -/
def blockPlaces : List (Nat × Nat) := [(421, 490), (568, 637), (715, 784)]

/-- The function builds an error. -/
theorem blockError {k : Nat × Nat} (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + word k.1) sp g) [(144, 8, link)] cost
      s) (deep : 8 ≤ depth) (place : k ∈ blockPlaces) (two : s.regs 2 = sp + word 48) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (Calls btcdAMD64ConvTBase (block + word k.2) sp g)
        [(144, 8, link)] cost u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
        u.regs 3 = sp + word 112 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  simp only [blockPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user seat code 112 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user (seat.forget fun _ => .tail _) code 120 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user (seat.forget fun _ => .tail _) code 128 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
    replace seat := seat.forget fun _ => .tail _
    x86_block text
    simp only [two]
    block_wipe user seat code text
    x86_block text
    simp only [zeroAdd, run.stack]
    exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
      .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

end BtcLean.Impl.ISA.X86.Taproot

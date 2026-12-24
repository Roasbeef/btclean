import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LeafHash
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.RootHash
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's control block parser on RV64

  parseControlBlockFields checks the length of a control block, takes the
  first byte apart and parses the internal key. It returns the structure of
  its fields in registers.

  Checked claims:
  * The function reaches the key parser exactly for the lengths that BIP341
    allows.
  * Every wrong length and every bad key returns an error whose type word is
    not zero.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def blockArea : List (Nat × Nat) := [(0, 144), (152, 24)]

/-- The linked address of the function. -/
abbrev block : Word := btcdRV64ParseControlBlockFieldsBase

/-- The state of the function in its frame. -/
abbrev InBlock := ReadyIn 176 blockArea

/-- The words that the function saves before it parses the key. -/
abbrev blockFields (link ptr cap first : Word) (n : Nat) : Fields :=
  [(39, 1, first), (40, 8, cap + -1), (112, 8, ptr + 1), (152, 8, ptr), (168, 8, cap),
    (48, 8, word n), (0, 8, link)]

variable {p : Permissions} {H : GoHeap} {S sp g link ptr cap : Word} {D depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The addresses of the cleared structure. -/
private theorem shift (k : Word) : sp + word 56 + k = sp + (word 56 + k) := BitVec.add_assoc _ _ _

/-- The length after the first 33 bytes. -/
private theorem rest_word (low : 33 ≤ n) : (word n : Word) + -33 = word (n - 33) := by
  have split : (word n : Word) = word (n - 33) + 33 := by
    conv_lhs => rw [show n = n - 33 + 33 by omega]
    exact BitVec.ofNat_add _ _
  rw [split, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The low five bits are the remainder. -/
private theorem rest_low (n : Nat) : (word n &&& 31 : Word) = word (n % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (31 : Word).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [word, BitVec.toNat_ofNat]
  omega

/-- The compiled test of the lowest bit. -/
private theorem odd_bit (x : Word) :
    (if BitVec.toNat (0 : Word) < BitVec.toNat (x &&& 1) then 1 else 0 : Word) &&& 0xff =
      if x &&& 1 = 0 then 0 else 1 := by
  have test : BitVec.toNat (0 : Word) < BitVec.toNat (x &&& 1) ↔ ¬x &&& 1 = 0 := by
    rw [show BitVec.toNat (0 : Word) = 0 from rfl, Nat.pos_iff_ne_zero]
    exact not_congr ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  by_cases h : x &&& 1 = 0
  · rw [ite_eq_right fun a => test.mp a h, ite_eq_left h]; rfl
  · rw [ite_eq_left (test.mpr h), ite_eq_right h]; rfl

/-- The compiled test for a rest of the capacity. -/
private theorem rest_mask (large : 33 ≤ cap.toNat) (small : cap.toNat < 2 ^ 63) :
    BitVec.sshiftRight (0 - (cap + -33)) 63 &&& 33 = if cap = 33 then 0 else 33 := by
  have low : 33#64 ≤ cap := large
  have high : cap < 0x8000000000000000#64 := small
  split <;> bv_decide

/-- Clear one word of the structure. -/
local macro "block_wipe " seat:ident code:ident text:ident ex:ident five:ident off:num : tactic =>
  `(tactic|
    (rv_window $text $ex
     try simp only [$five:ident, shift]
     refine put $seat $code $off 8 (of_decide_eq_true rfl) (by decide) (by decide)
       (fun _ => Scan.read_eight _ _ _) fun m $seat $text => ?_
     replace $seat := ($seat).forget fun _ => .tail _))

/-- The prologue saves the pointer and clears the structure. -/
theorem blockEnter (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : GoLocals writerAssert p H ⟨S, D, 32⟩ g I start start [(8, 24)] [] 0 s.mem)
    (deep : 144 ≤ D) (pc : s.pc = block) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InBlock p H (S - word 144) g (D - 144) I start start (block + 74) [(0, 8, link)] 0 u ∧
        u.regs 5 = S - word 144 + word 56 ∧ ∀ k, 10 ≤ k → k ≤ 12 → u.regs k = s.regs k := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 144, D - 144, 176⟩ g I start start blockArea []
      0 s.mem := h.deeper (k := 144) deep rfl
  have base : S + -144 = S - word 144 := (BitVec.sub_eq_add_neg _ _).symm
  have low : (S + -16).toNat = S.toNat - 16 := by
    rw [show S + -16 = S - word 16 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, low]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  replace seat := seat.forget (l' := [(0, 8, link)]) (by simp)
  block_wipe seat code text ex shift 56
  block_wipe seat code text ex shift 64
  block_wipe seat code text ex shift 72
  block_wipe seat code text ex shift 80
  block_wipe seat code text ex shift 88
  block_wipe seat code text ex shift 96
  block_wipe seat code text ex shift 104
  refine ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- A block with fewer than 33 bytes. -/
theorem blockShort (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 74) l cost s) (size : s.regs 11 = word n)
    (small : n < 2 ^ 63) (short : n < 33) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (block + 534) l cost u ∧ u.regs 5 = s.regs 5 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by
    rw [size, decide_eq_true_iff, small_int small, show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl⟩

/-- A block with more than 128 nodes. -/
theorem blockLong (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 74) l cost s) (size : s.regs 11 = word n)
    (small : n < 2 ^ 63) (long : 4129 < n) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (block + 430) l cost u ∧ u.regs 5 = s.regs 5 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int small, show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  rv_window text ex
  rw [ite_eq_left (by
    rw [size, decide_eq_true_iff, small_int small,
      show (BitVec.signExtend 64 (BitVec.truncate 32 4129#64)).toInt = 4129 by decide]
    omega)]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl⟩

/-- A block whose path is not a list of nodes. -/
theorem blockOdd (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 74) l cost s) (size : s.regs 11 = word n)
    (range : 33 ≤ n ∧ n ≤ 4129) (odd : (n - 33) % 32 ≠ 0) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first (block + 326) l cost u ∧ u.regs 5 = s.regs 5 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  rv_window text ex
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show (BitVec.signExtend 64 (BitVec.truncate 32 4129#64)).toInt = 4129 by decide]
    omega)]
  rv_window text ex
  rw [size, rest_word range.1, rest_low, ite_eq_left (by
    rw [bne_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, show BitVec.toNat (0 : Word) = 0 from rfl] at this
    omega)]
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl⟩

/-- For a valid length the function parses the internal key. -/
theorem blockKey (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 74) [(0, 8, link)] cost s)
    (args : s.regs 10 = ptr ∧ s.regs 11 = word (33 + 32 * n) ∧ s.regs 12 = cap) (small : n ≤ 128)
    (read : Span (fun x => p.readable x ∧ I x) ptr 1) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first btcdRV64SchnorrParsePubKeyBase
        (blockFields link ptr cap (readLE start ptr 1) (32 * n)) cost u ∧ u.regs 1 = block + 138 ∧
        u.regs 10 = ptr + 1 ∧ u.regs 11 = 32 ∧ u.regs 12 = cap + -1 := by
  obtain ⟨a10, size, a12⟩ := args
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show BitVec.toInt (33 : Word) = 33 by decide]
    omega)]
  rv_window text ex
  rw [ite_eq_right (by
    rw [size, decide_eq_true_iff, small_int (by omega),
      show (BitVec.signExtend 64 (BitVec.truncate 32 4129#64)).toInt = 4129 by decide]
    omega)]
  rv_window text ex
  rw [size, rest_word (by omega), Nat.add_sub_cancel_left, rest_low, ite_eq_right (by
    rw [Nat.mul_mod_right]
    decide)]
  have seat := h.locals
  rv_window text ex
  simp only [h.stack]
  refine put seat code 48 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, a12]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, a10]
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack, a10]
  refine put seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [h.stack, a12]
  refine put seat code 40 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [h.stack, a10]
  rw [seat.frame.read (read.mono fun _ h => h.2)]
  refine ⟨⟨Nat.mod_one _, read.mono fun _ h => h.1⟩, ?_⟩
  refine put (x := readLE start ptr 1) seat code 39 1 (of_decide_eq_true rfl) (by decide)
    (by decide) (fun q => (Taproot.read_low q _ _).trans ?_) fun m5 seat text => ?_
  · simp only [readLE]
    generalize start _ = b
    bv_decide
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The three places at which the function builds an error, each with the end
of its branch. -/
def blockPlaces : List (Nat × Nat) := [(326, 390), (430, 494), (534, 598)]

/-- The function builds an error. -/
theorem blockError {k : Nat × Nat}
    (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + word k.1) [(0, 8, link)] cost s)
    (place : k ∈ blockPlaces) (five : s.regs 5 = sp + word 56) :
    CheckedArrives p s fun u =>
      InBlock p H sp g depth I start first btcdRV64ConvTTrampolineBase [(0, 8, link)] cost u ∧
        u.regs 1 = block + word k.2 ∧ u.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        u.regs 11 = sp + word 120 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  simp only [blockPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    rv_window text ex
    simp only [h.stack]
    refine put seat code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    rv_window text ex
    simp only [h.stack]
    refine put (seat.forget fun _ => .tail _) code 128 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    rv_window text ex
    simp only [h.stack]
    refine put (seat.forget fun _ => .tail _) code 136 8 (of_decide_eq_true rfl) (by decide)
      (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
    replace seat := seat.forget fun _ => .tail _
    block_wipe seat code text ex five 56
    block_wipe seat code text ex five 64
    block_wipe seat code text ex five 72
    block_wipe seat code text ex five 80
    block_wipe seat code text ex five 88
    block_wipe seat code text ex five 96
    block_wipe seat code text ex five 104
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩,
      by change _ + _ = _; decide, by change _ + _ = _; decide, congrArg (· + word 120) h.stack⟩

/-- The function returns the error that it built. -/
theorem blockReject {k : Nat × Nat}
    (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + word k.2) l cost s)
    (place : k ∈ blockPlaces) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 144 ∧ u.regs 27 = g ∧
      u.regs 8 ≠ 0 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  simp only [blockPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    rv_window text ex
    simp only [h.stack, cell]
    exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
      h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), get, even,
      trivial, h.thread, trivial⟩

/-- The function returns the error of the key parser. -/
theorem blockFail (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 138) l cost s) (error : s.regs 11 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 144 ∧ u.regs 27 = g ∧
      u.regs 8 ≠ 0 ∧ GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first blockArea [] cost
        u.mem := by
  have h := h.forget (l' := [(0, 8, link)]) (by simpa using at_)
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have seat := h.locals
  rv_window text ex
  rw [ite_eq_right (by simpa using error)]
  have five := h.stack
  block_wipe seat code text ex five 56
  block_wipe seat code text ex five 64
  block_wipe seat code text ex five 72
  block_wipe seat code text ex five 80
  block_wipe seat code text ex five 88
  block_wipe seat code text ex five 96
  block_wipe seat code text ex five 104
  have slots {q : Word} {k : Nat} (slot : Slot 176 q k) : DataAccess p.readable (sp + q) k :=
    seat.frame.get slot
  have cell := seat.holds (0, 8, _) (.head _)
  dsimp only at cell
  rw [show sp + word 0 = sp from BitVec.add_zero _] at cell
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨slots (by decide), slots (by decide), (h.linkGet (.head _) (by decide)).1, even, trivial,
    h.thread, error,
    seat.forget (List.forall_mem_nil _)⟩

/-- The registers of a parsed block. Go moves the start of the empty path
back to the start of the block if the capacity ends there. -/
def BlockRegs (ptr cap first : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 10 = ptr + 1 ∧ r 11 = 32 ∧ r 12 = cap + -1 ∧
    r 13 = (if first &&& 1 = 0 then 0 else 1) ∧ r 14 = first &&& -2 ∧
    r 15 = ptr + (if cap = 33 then 0 else 33) ∧ r 16 = word n ∧ r 17 = cap + -33

/-- The function returns the parts of the block. -/
theorem blockGood {first' : Word} (code : Linked p I start (block, btcdRV64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (block + 138) (blockFields link ptr cap first' n)
      cost s) (fine : s.regs 11 = 0) (range : 33 ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 144 ∧ u.regs 27 = g ∧
      u.regs 8 = 0 ∧ BlockRegs ptr cap first' n u.regs ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first blockArea [] cost u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have seat := h.locals
  rv_window text ex
  rw [ite_eq_left (by simpa using fine)]
  have five := h.stack
  block_wipe seat code text ex five 56
  block_wipe seat code text ex five 64
  block_wipe seat code text ex five 72
  block_wipe seat code text ex five 80
  block_wipe seat code text ex five 88
  block_wipe seat code text ex five 96
  block_wipe seat code text ex five 104
  have slots {q : Word} {k : Nat} (slot : Slot 176 q k) : DataAccess p.readable (sp + q) k :=
    seat.frame.get slot
  have a0 : readLE _ (sp + 112) 8 = ptr + 1 := seat.holds (112, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨slots (by decide), ?_⟩
  refine put seat code 56 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 64 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a0 : readLE _ (sp + 40) 8 = cap + -1 := seat.holds (40, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨slots (by decide), ?_⟩
  refine put seat code 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have a0 : readLE _ (sp + 39) 1 = first' := seat.holds (39, 1, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨slots (by decide), ?_⟩
  refine put (x := if first' &&& 1 = 0 then 0 else 1) seat code 80 1 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun q => (Taproot.read_low q _ _).trans (odd_bit _))
    fun m3 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 81 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Taproot.read_low q _ _) fun m4 seat text => ?_
  have a0 : readLE _ (sp + 168) 8 = cap := seat.holds (168, 8, _) (by simp)
  have a1 : readLE _ (sp + 152) 8 = ptr := seat.holds (152, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, rest_mask range.1 range.2]
  refine ⟨slots (by decide), slots (by decide), ?_⟩
  refine put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have a0 : readLE _ (sp + 48) 8 = word n :=
    seat.holds (48, 8, _) (List.mem_of_getElem? (i := 11) rfl)
  rv_window text ex
  simp only [h.stack, a0]
  refine ⟨slots (by decide), ?_⟩
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  have a0 : readLE _ (sp + 56) 8 = ptr + 1 := seat.holds (56, 8, _) (by simp)
  have a1 : readLE _ (sp + 64) 8 = 32 := seat.holds (64, 8, _) (by simp)
  have a2 : readLE _ (sp + 72) 8 = cap + -1 := seat.holds (72, 8, _) (by simp)
  have a3 : readLE _ (sp + 80) 1 = if first' &&& 1 = 0 then 0 else 1 :=
    seat.holds (80, 1, _) (List.mem_of_getElem? (i := 4) rfl)
  have cell := seat.holds (0, 8, _) (List.mem_of_getElem? (i := 14) rfl)
  dsimp only at cell
  rw [show sp + word 0 = sp from BitVec.add_zero _] at cell
  rv_window text ex
  simp only [h.stack, a0, a1, a2, a3, cell]
  exact ⟨slots (by decide), slots (by decide), slots (by decide), slots (by decide),
    (h.linkGet (List.mem_of_getElem? (i := 6) rfl) (by decide)).1, even, trivial, h.thread, trivial,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, seat.forget (List.forall_mem_nil _)⟩

end BtcLean.Impl.ISA.RV64.Taproot

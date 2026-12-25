import BtcLean.Impl.ISA.X86.BlockParse

/-!
  # The returns of btcd's control block parser on x86-64

  After the key parser, parseControlBlockFields either passes its error on or
  fills the structure in its frame and loads it into registers. The error of
  the result is in the stack frame of the caller.

  Checked claims:
  * Every wrong length and every bad key returns an error whose type word is
    not zero.
  * Otherwise the registers hold the parts of the block and the error is null.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link ptr cap : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The compiled test of the lowest bit. -/
private theorem odd_bit (x : Word) :
    (if (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 x &&& 1))) == 0) = true then 1 else 0 : Word) &&& 0xff =
      if x &&& 1 = 0 then 0 else 1 := by
  split <;> split <;> bv_decide

/-- The compiled mask for the leaf version. -/
private theorem even_byte {x : Word} (byte : x &&& 0xff = x) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& -2)) =
      x &&& -2 := by bv_decide

/-- A move of 32 bits keeps the leaf version. -/
private theorem even_same {x : Word} (byte : x &&& 0xff = x) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& -2)) = x &&& -2 := by bv_decide

/-- The compiled test for a rest of the capacity. -/
private theorem path_mask (large : 33 ≤ cap.toNat) (small : cap.toNat < 2 ^ 63) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.sshiftRight (-(cap + -33)) 63 &&& 33)) =
      if cap = 33 then 0 else 33 := by
  rw [← rest_mask large small]
  generalize cap + -33 = x
  bv_decide

/-- The function returns the error that it built. -/
theorem blockReject {k : Nat × Nat} (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + word k.2) sp g) [(144, 8, link)] cost
      s) (place : k ∈ blockPlaces) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 152) g u ∧
      readLE u.mem (sp + word 152) 8 ≠ 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start first blockArea [] cost u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have g0 := h.get user (q := 136) (k := 8) (by decide)
  have g1 := h.get user (q := 144) (k := 8) (by decide)
  simp only [blockPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · dsimp only [word]
    x86_block text
    simp only [zeroAdd, run.stack]
    refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
      h.get user (by decide), h.get user (by decide), h.get user (by decide),
      h.get user (by decide), h.get user (by decide), ?_⟩
    refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    have back : readLE m1 (sp + 144) 8 = link := seat.holds (144, 8, _) (by field_mem)
    have error : readLE m1 (sp + 152#64) 8 = _ := seat.holds (152, 8, _) (by field_mem)
    x86_block text
    simp only [run.stack]
    exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
      ⟨back, rfl, run.thread, run.low, run.high⟩, by rw [error]; decide,
      seat.forget (List.forall_mem_nil _)⟩

/-- The function returns the error of the key parser. -/
theorem blockFail (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 168) sp g) l cost s)
    (error : s.regs 3 ≠ 0) (at_ : (144, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 152) g u ∧
      readLE u.mem (sp + word 152) 8 ≠ 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start first blockArea [] cost u.mem := by
  have h := h.forget (l' := [(144, 8, link)]) (by simpa using at_)
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have g0 := h.get user (q := 136) (k := 8) (by decide)
  have g1 := h.get user (q := 144) (k := 8) (by decide)
  x86_block text
  rw [ite_eq_right (by simpa using error)]
  x86_block text
  simp only [run.stack]
  block_wipe user seat code text
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user (by decide), h.get user (by decide), ?_⟩
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have back : readLE m1 (sp + 144) 8 = link := seat.holds (144, 8, _) (by field_mem)
  have type : readLE m1 (sp + word 152) 8 = _ := seat.holds (152, 8, _) (by field_mem)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, by rw [type]; exact error,
    seat.forget (List.forall_mem_nil _)⟩

/-- The registers of a parsed block. Go moves the start of the empty path
back to the start of the block if the capacity ends there. -/
def BlockRegs (ptr cap first : Word) (n : Nat) (r : Nat → Word) : Prop :=
  r 0 = ptr + 1 ∧ r 3 = 32 ∧ r 1 = cap + -1 ∧
    r 7 = (if first &&& 1 = 0 then 0 else 1) ∧ r 6 = first &&& -2 ∧
    r 8 = ptr + (if cap = 33 then 0 else 33) ∧ r 9 = word n ∧ r 10 = cap + -33

/-- The function returns the parts of the block and a null error. -/
theorem blockGood {first' : Word} (user : Canonical p)
    (code : Linked p I start (block, btcdAMD64ParseControlBlockFields))
    (h : InBlock p H sp g depth I start first (Runs (block + 168) sp g)
      (blockFields link ptr cap first' n) cost s) (fine : s.regs 3 = 0)
    (byte : first' &&& 0xff = first') (range : 33 ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 152) g u ∧
      readLE u.mem (sp + word 152) 8 = 0 ∧ BlockRegs ptr cap first' n u.regs ∧
      GoLocals writerAssert p H ⟨sp, depth, 192⟩ g I start first blockArea [] cost u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  have g0 := h.get user (q := 136) (k := 8) (by decide)
  have g1 := h.get user (q := 144) (k := 8) (by decide)
  x86_block text
  rw [ite_eq_left (by simpa using fine)]
  x86_block text
  simp only [run.stack]
  block_wipe user seat code text
  have a0 : readLE _ (sp + 104) 8 = ptr + 1 := seat.holds (104, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  refine put user seat code 48 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 56 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have a0 : readLE _ (sp + 32) 8 = cap + -1 := seat.holds (32, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  refine put user seat code 64 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have a0 : readLE _ (sp + 31) 1 = first' := seat.holds (31, 1, _) (by field_mem)
  have a1 : readLE _ (sp + 184) 8 = cap := seat.holds (184, 8, _) (by field_mem)
  have a2 : readLE _ (sp + 168) 8 = ptr := seat.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2]
  rw [even_byte byte, path_mask range.1 range.2]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide), ?_⟩
  refine put (x := if first' &&& 1 = 0 then 0 else 1) user seat code 72 1 (of_decide_eq_true rfl)
    (by decide) (fun q => (read_low q _ _).trans (odd_bit _)) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine put user seat code 73 1 (of_decide_eq_true rfl) (by decide)
    (fun q => read_low q _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  have a0 : readLE _ (sp + 40) 8 = word n := seat.holds (40, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0]
  refine ⟨h.get user (by decide), ?_⟩
  refine put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  have a0 : readLE _ (sp + 48) 8 = ptr + 1 := seat.holds (48, 8, _) (by field_mem)
  have a1 : readLE _ (sp + 56) 8 = 32 := seat.holds (56, 8, _) (by field_mem)
  have a2 : readLE _ (sp + 64) 8 = cap + -1 := seat.holds (64, 8, _) (by field_mem)
  have a3 : readLE _ (sp + 72) 1 = if first' &&& 1 = 0 then 0 else 1 :=
    seat.holds (72, 1, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), ?_⟩
  refine putWordsAt user seat code 152 rfl (by simp only [word]; bv_decide) (of_decide_eq_true rfl)
    (by decide) fun m8 seat text => ?_
  have back : readLE m8 (sp + 144) 8 = link := seat.holds (144, 8, _) (by field_mem)
  have type : readLE m8 (sp + word 152) 8 = _ := seat.holds (152, 8, _) (.head _)
  replace seat := seat.forget (List.forall_mem_nil _)
  x86_block text
  simp only [run.stack]
  rw [even_same byte]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, type.trans run.low,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, seat⟩

end BtcLean.Impl.ISA.X86.Taproot

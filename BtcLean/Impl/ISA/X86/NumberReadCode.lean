import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.X86.BorrowMask
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # The code of btcd's x86-64 number parser

  MakeScriptNum gets the limit of the item as an argument. The numeric opcodes
  ask for four bytes and the timelock opcodes for five. The module
  `ScriptNumber.lean` treats the case of an item of at most four bytes. This
  one has both limits and the error for a longer item.

  Checked claims:
  * The prologue tells the three cases apart: an empty item, an item within the
    limit and a longer one.
  * One turn of the loop adds one byte, and the end applies the sign.
  * For a longer item the routine builds a script error.
-/

namespace BtcLean.Impl.ISA.X86.NumberRead

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64MakeScriptNumBase

/-- The frame of the routine and its five argument slots. -/
abbrev layout : Layout := ⟨48, 40⟩

variable {p : Permissions} {H : GoHeap} {sp g src link : Word} {depth n i limit : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine opens its frame and looks at the length of the item. -/
theorem opens (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (run : Runs here (sp + word 48) g s) (len : s.regs 3 = word n) (small : n < 2 ^ 31)
    (four : s.regs 6 = word limit) (most : limit ≤ 5) (lax : (s.regs 7).truncate 8 = 0)
    (at_ : s.regs 0 = src) :
    CheckedArrives p s fun u =>
      Runs (here + if limit < n then 216 else if n = 0 then 204 else 320) sp g u ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 u.mem ∧ u.regs 0 = src ∧
      u.regs 3 = word n ∧ (¬limit < n → n ≠ 0 → u.regs 1 = 0 ∧ u.regs 2 = 0) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  go_spill user code h text 56 8
  go_step text run [at_, len, four]
  have num (k : Nat) (lt : k < 2 ^ 31) : (word k).toInt = k := word_signed (by omega)
  rw [num n small, num limit (by omega)]
  by_cases long : limit < n
  · rw [ite_eq_left (by simpa using long), ite_eq_left long]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_,
      len, absurd long⟩
  rw [ite_eq_right (by simpa using long), ite_eq_right long]
  go_step text run [lax]
  rw [ite_eq_left (by decide)]
  go_step text run [len]
  by_cases zero : n = 0
  · subst zero
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_,
      len, fun _ => absurd rfl⟩
  have some' : n ≤ 5 := by omega
  rw [ite_eq_right (by interval_cases n <;> simp_all [word]), ite_eq_right zero]
  go_step text 320 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_, len,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- One turn of the loop adds one byte. -/
theorem round (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum))
    (run : Runs (here + 320) sp g s) (len : s.regs 3 = word n) (few : n ≤ 5) (more : i < n)
    (idx : s.regs 1 = word i) (at_ : s.regs 0 = src) {b acc : Word} (sum : s.regs 2 = acc)
    (allow : UserSpan p.readable (src + word i) 1) (byte : readLE s.mem (src + word i) 1 = b) :
    CheckedArrives p s fun u => Runs (here + 320) sp g u ∧ u.mem = s.mem ∧ u.regs 0 = src ∧
      u.regs 3 = word n ∧ u.regs 1 = word (i + 1) ∧ u.regs 2 = acc ||| b <<< (8 * i) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [at_, len, idx]
  rw [ite_eq_left (by interval_cases n <;> interval_cases i <;> decide)]
  go_step text 320 run [at_, len, idx, byte, sum]
  have ones (x : Word) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  refine ⟨allow, by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    rfl, at_, len, by rw [word, word, BitVec.ofNat_add]; rfl, ?_⟩
  have small : i < 5 := by omega
  simp only [put]
  interval_cases i <;> simp [word, ones]

/-- After the last byte the sign is applied. -/
theorem close {last : BitVec 8} {acc : Word}
    (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 320) sp g s)
    (len : s.regs 3 = word (n + 1)) (few : n < 5) (idx : s.regs 1 = word (n + 1))
    (at_ : s.regs 0 = src) (sum : s.regs 2 = acc) (allow : UserSpan p.readable (src + word n) 1)
    (byte : readLE s.mem (src + word n) 1 = last.zeroExtend 64) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 3 = 0 ∧
      u.regs 0 = if (last.zeroExtend 64 : Word) &&& 128 = 0 then acc
        else -(acc &&& ~~~((128 : Word) <<< (8 * n))) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret := h.holds (48, 8, link) (.head _)
  dsimp only at ret
  have less : word (n + 1) + -1 = word n := word_pred (Nat.succ_pos n)
  have back : word (n + 1) + (src + -1) = src + word n := by
    rw [BitVec.add_comm src, ← BitVec.add_assoc, less, BitVec.add_comm]
  refine from_pc run.pc ?_
  go_step text run [at_, len, idx]
  rw [ite_eq_right (by simp)]
  go_step text run [at_, len, back, byte]
  refine ⟨allow, ?_⟩
  by_cases plain : (last.zeroExtend 64 : Word) &&& 128 = 0
  · rw [ite_eq_left (by simp only [beq_iff_eq]; clear byte; bv_decide), ite_eq_left plain]
    go_step text run [ret]
    exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, sum⟩
  rw [ite_eq_right (by simp only [beq_iff_eq]; clear byte; bv_decide), ite_eq_right plain]
  go_step text run [ret, len, sum, less]
  refine ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, ?_⟩
  interval_cases n <;> simp [word, BitVec.and_comm]

/-- An empty item is zero. -/
theorem empty (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 204) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 3 = 0 ∧
      u.regs 0 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- For a longer item the routine builds an error in its frame and converts it. -/
theorem complain (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 216) sp g s) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start first
        [(32, 8, word 53), (24, 8, ptr), (16, 8, word 19), (48, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + 263) sp g m u ∧ u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
      u.regs 3 = sp + word 16 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 16 8 (word 19) rfl
  go_step text run []
  go_put user code k text 24 8 (here + 3428480#64) rfl
  go_step text run []
  go_put user code k text 32 8 (word 53) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2797856#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The routine returns the converted error. -/
theorem refuse {cost : Nat} {l : Segwit.Fields} (mem : (48, 8, link) ∈ l)
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 263) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 3 = btcdAMD64ErrorITabBase := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) mem
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.NumberRead

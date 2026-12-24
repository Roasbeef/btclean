import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The blocks of removeSignature on x86-64

  OP_CHECKSIG passes the script code and the signature. The routine builds the
  push of the signature, removes it from the script code and reports whether
  the length changed.

  Checked claims:
  * The routine passes its saved script slice and the new push.
  * The low byte of RDI tells whether the two lengths differ.
-/

namespace BtcLean.Impl.ISA.X86.Removal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64RemoveSignatureBase

/-- The frame of the routine and the four argument slots that it writes. -/
abbrev layout : Layout := ⟨56, 32⟩

/-- The return address and the saved script slice. -/
abbrev args (link src : Word) (size cap : Nat) : Fields :=
  [(56, 8, link), (64, 8, src), (72, 8, word size), (80, 8, word cap)]

variable {p : Permissions} {H : GoHeap} {sp g link src sig : Word} {depth size cap n k cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine saves its arguments and asks for the push of the signature. -/
theorem build (h : Kept p H layout sp g depth I start first [(56, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveSignature)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 56) g s) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word size) (room : s.regs 1 = word cap) (item : s.regs 7 = sig)
    (count : s.regs 6 = word n) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start first (args link src size cap) 0 q ∧
      Enters btcdAMD64PushEncodingBase (here + 48) sp g q u ∧ u.regs 0 = sig ∧
      u.regs 3 = word n := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 56) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 56).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 56 - 8 = sp + word 48 := by rw [word, word]; bv_decide
  have down : sp + word 48 - 48 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 48 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down]
  refine h.put user code 88 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, room]
  refine h.put user code 80 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, len]
  refine h.put user code 72 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, ptr]
  refine h.put user code 64 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h (args link src size cap)
  x86_block text
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, item, count⟩

/-- The routine removes the push from its saved script slice. -/
theorem remove (h : Kept p H layout sp g depth I start first (args link src size cap) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveSignature)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 48) sp g s) :
    CheckedArrives p s fun u => Enters btcdAMD64FindAndDeleteBase (here + 77) sp g s.mem u ∧
      u.regs 0 = src ∧ u.regs 3 = word size ∧ u.regs 1 = word cap ∧ u.regs 7 = s.regs 0 ∧
      u.regs 6 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  have srcAt : readLE s.mem (sp + 64) 8 = src := h.holds (64, 8, _) (by field_mem)
  have sizeAt : readLE s.mem (sp + 72) 8 = word size := h.holds (72, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 80) 8 = word cap := h.holds (80, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [srcAt, sizeAt, capAt]
  exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), h.get user 80 8 (by decide),
    h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The routine compares the lengths and returns the slice. -/
theorem leave (h : Kept p H layout sp g depth I start first (args link src size cap) cost s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveSignature)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 77) sp g s) (len : s.regs 3 = word k)
    (short : k < 2 ^ 63) (bound : size < 2 ^ 63) :
    CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
      (u.regs 7).truncate 8 = (if k = size then 0 else 1) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have sizeAt : readLE s.mem (sp + 72) 8 = word size := h.holds (72, 8, _) (by field_mem)
  have link' : readLE s.mem (sp + 56#64) 8 = link := h.holds (56, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [sizeAt, link', len]
  refine ⟨h.get user 72 8 (by decide), h.get user 48 8 (by decide), h.get user 56 8 (by decide),
    canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩, ?_⟩
  rw [low_flag]
  by_cases same : k = size
  · rw [ite_eq_left same, ite_eq_right (by simp [same])]
  rw [ite_eq_right same, ite_eq_left (by simpa using mt (word_eq_iff short bound).mp same)]

end BtcLean.Impl.ISA.X86.Removal

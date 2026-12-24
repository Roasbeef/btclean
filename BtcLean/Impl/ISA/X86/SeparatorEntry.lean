import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoTokens
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The entry of removeOpcodeRaw on x86-64

  btcd removes OP_CODESEPARATOR from a script code with removeOpcodeRaw. The
  routine returns an empty script at once. Otherwise it saves the slice,
  clears a tokenizer record and enters its loop without an output buffer.

  Checked claims:
  * The entry saves the arguments at the offsets that the loop reads.
  * The first record has the cursor zero and no error.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64RemoveOpcodeRawBase

/-- The frame of the routine and its four argument slots. -/
abbrev layout : Layout := ⟨192, 32⟩

/-- The saved arguments and the return address. -/
abbrev args (link src : Word) (size cap : Nat) : Fields :=
  [(192, 8, link), (200, 8, src), (208, 8, word size), (216, 8, word cap), (224, 1, 171)]

/-- The registers at the head of the loop: the output slice and the position. -/
def Loads (sp buf len room : Word) (pos : Nat) (r : Nat → Word) : Prop :=
  r 2 = sp + word 80 ∧ r 6 = word pos ∧ r 8 = buf ∧ r 9 = room ∧ r 10 = len

variable {p : Permissions} {H : GoHeap} {sp g link src : Word} {depth size cap : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine opens its frame and saves the pointer of the script. -/
private theorem prologue (h : Kept p H layout sp g depth I start first [(192, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs here (sp + word 192) g s) (ptr : s.regs 0 = src) :
    CheckedArrives p s fun u => Runs (here + 34) sp g u ∧ u.regs 0 = src ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧ u.regs 7 = s.regs 7 ∧
      Kept p H layout sp g depth I start first [(200, 8, src), (192, 8, link)] 0 u.mem := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 128) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 192 + -64).toNat := by
    rw [show sp + word 192 + -64 = sp + word 128 by rw [word, word]; bv_decide, guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 192 - 8 = sp + word 184 := by rw [word, word]; bv_decide
  have down : sp + word 184 - 184 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 184 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, ptr]
  refine h.put user code 200 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, ptr, rfl, rfl, rfl,
    h.forget fun q mem => (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> field_mem)⟩

/-- An empty script is returned as it is. -/
theorem empty (h : Kept p H layout sp g depth I start first [(192, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs here (sp + word 192) g s) (canonical : link.toNat < 2 ^ 47)
    (ptr : s.regs 0 = src) (zero : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 200) g u ∧
      u.regs 0 = src ∧ u.regs 3 = 0 ∧ u.regs 1 = s.regs 1 ∧
      Kept p H layout sp g depth I start first [(200, 8, src), (192, 8, link)] 0 u.mem := by
  refine arrives_bind (prologue h code user run ptr) fun t ⟨run, r0, r3, r1, r7, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  rw [ite_eq_left (by rw [r3, zero]; rfl)]
  x86_block text
  have link' : readLE t.mem (sp + word 192) 8 = link := h.holds (192, 8, link) (by field_mem)
  simp only [run.stack, BitVec.reduceAdd]
  exact ⟨h.get user 184 8 (by decide), h.get user 192 8 (by decide),
    by erw [link']; exact canonical,
    ⟨link', rfl, run.thread, run.low, run.high⟩, r0, r3.trans zero, r1, h⟩

/-- The routine saves its arguments and clears the record of the tokenizer. -/
theorem enter (h : Kept p H layout sp g depth I start first [(192, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64RemoveOpcodeRaw)) (user : Canonical p)
    (run : Runs here (sp + word 192) g s) (ptr : s.regs 0 = src) (len : s.regs 3 = word size)
    (room : s.regs 1 = word cap) (op : (s.regs 7).truncate 8 = (171 : BitVec 8))
    (positive : word size ≠ 0) :
    CheckedArrives p s fun u => Runs (here + 168) sp g u ∧ Loads sp 0 0 0 0 u.regs ∧
      Kept p H layout sp g depth I start first (tokens 80 src size cap 0 ++ args link src size cap)
        0 u.mem := by
  refine arrives_bind (prologue h code user run ptr) fun t ⟨run, r0, r3, r1, r7, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  rw [ite_eq_right (by rw [r3, len]; simpa using positive)]
  x86_block text
  simp only [zero_add_word, run.stack]
  refine h.put user code 224 1 (x := 171) (of_decide_eq_true rfl) (by decide)
    (fun q => by
      rw [r7, readByte]
      simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte,
        Nat.mul_zero, BitVec.ushiftRight_zero]
      bv_decide) fun q0 h text => ?_
  go_store user code h text run 216 8 (word cap) (r1.trans room)
  go_store user code h text run 208 8 (word size) (r3.trans len)
  go_forget h [(208, 8, word size), (216, 8, word cap), (224, 1, 171), (192, 8, link)]
  go_store user code h text run 200 8 src r0
  go_forget h (args link src size cap)
  go_wipe user code h text run 80 88 []
  go_wipe user code h text run 96 104 [(108, 4)]
  go_wipe user code h text run 112 120 []
  go_wipe user code h text run 128 136 []
  go_wipe user code h text run 144 152 []
  go_wipe user code h text run 152 160 [(152, 8)]
  go_store user code h text run 80 8 src r0
  go_store user code h text run 88 8 (word size) (r3.trans len)
  go_store user code h text run 96 8 (word cap) (r1.trans room)
  x86_block text
  simp only [zero_add_word, run.stack]
  refine h.put user code 112 4 (x := 0xffffffff) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by decide)) fun q0 h text => ?_
  go_forget h (tokens 80 src size cap 0 ++ args link src size cap)
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩

end BtcLean.Impl.ISA.X86.Separators

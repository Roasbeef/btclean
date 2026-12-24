import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.DeletionCopy
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # The entry of FindAndDelete on x86-64

  btcd removes the push of a signature from a script code with FindAndDelete.
  An empty pattern returns the script at once. Otherwise the routine first
  allocates a buffer as large as the script.

  Checked claims:
  * The entry saves both slices at the offsets that the loop reads.
  * The loop starts with an empty output and both offsets at zero.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64FindAndDeleteBase

/-- The frame of the routine and the five argument slots that it writes. -/
abbrev layout : Layout := ⟨120, 40⟩

/-- The return address and the saved arguments: the script slice and the
pattern without its capacity. -/
abbrev args (link src : Word) (size cap : Nat) (pat : Word) (n : Nat) : Fields :=
  [(120, 8, link), (128, 8, src), (136, 8, word size), (144, 8, word cap), (152, 8, pat),
    (160, 8, word n)]

/-- The registers at the copy: the buffer, the two offsets and the flag. -/
def Loads (buf : Word) (size k cut pos : Nat) (changed : Bool) (r : Nat → Word) : Prop :=
  r 0 = buf ∧ r 3 = word size ∧ r 6 = word k ∧ r 2 = word cut ∧ r 1 = word pos ∧
    r 7 = mark changed

variable {p : Permissions} {H : GoHeap} {sp g link src pat : Word} {depth size cap n cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

private theorem prologue (h : Kept p H layout sp g depth I start first [(120, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs here (sp + word 120) g s) (ptr : s.regs 0 = src) (pattern : s.regs 7 = pat) :
    CheckedArrives p s fun u => Runs (here + 34) sp g u ∧ u.regs 0 = src ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧ u.regs 7 = pat ∧ u.regs 6 = s.regs 6 ∧
      Kept p H layout sp g depth I start first [(120, 8, link)] 0 u.mem := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 120) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 120).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 120 - 8 = sp + word 112 := by rw [word, word]; bv_decide
  have down : sp + word 112 - 112 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 112 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, ptr]
  refine h.put user code 128 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, pattern]
  refine h.put user code 152 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h [(120, 8, link)]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, ptr, rfl, rfl, pattern, rfl, h⟩

/-- An empty pattern leaves the script as it is. -/
theorem empty (h : Kept p H layout sp g depth I start first [(120, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs here (sp + word 120) g s) (canonical : link.toNat < 2 ^ 47)
    (ptr : s.regs 0 = src) (none : s.regs 6 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧
      u.regs 0 = src ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
      Kept p H layout sp g depth I start first [(120, 8, link)] 0 u.mem := by
  refine arrives_bind (prologue h code user run ptr rfl) fun t ⟨run, r0, r3, r1, r7, r6, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  have link' : readLE t.mem (sp + 120#64) 8 = link := h.holds (120, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  rw [ite_eq_left (by rw [r6, none]; rfl)]
  go_step text run [link']
  exact ⟨h.get user 112 8 (by decide), h.get user 120 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, r0, r3, r1, h⟩

/-- The routine saves its arguments and asks for a buffer. -/
theorem reserve (h : Kept p H layout sp g depth I start first [(120, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 120) g s) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word size) (room : s.regs 1 = word cap) (pattern : s.regs 7 = pat)
    (count : s.regs 6 = word n) (some : word n ≠ 0) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start first (args link src size cap pat n) 0 q ∧
      Enters btcdAMD64MakeSliceBase (here + 101) sp g q u ∧ u.regs 0 = btcdAMD64ByteTypeBase ∧
      u.regs 3 = word 0 ∧ u.regs 1 = word size := by
  refine arrives_bind (prologue h code user run ptr pattern)
    fun t ⟨run, r0, r3, r1, r7, r6, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  rw [ite_eq_right (by rw [r6, count]; simpa using some)]
  go_store user code h text run 136 8 (word size) (r3.trans len)
  go_store user code h text run 128 8 src r0
  go_store user code h text run 160 8 (word n) (r6.trans count)
  go_store user code h text run 152 8 pat r7
  go_store user code h text run 144 8 (word cap) (r1.trans room)
  go_forget h (args link src size cap pat n)
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2341760 = btcdAMD64ByteTypeBase), rfl, r3.trans len⟩

/-- The loop starts with an empty output. -/
theorem started (h : Kept p H layout sp g depth I start first (args link src size cap pat n) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (run : Runs (here + 101) sp g s) :
    CheckedArrives p s fun u => Runs (here + 153) sp g u ∧
      Loads (s.regs 0) size 0 0 0 false u.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have sizeAt : readLE s.mem (sp + 136) 8 = word size := h.holds (136, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 153 run [sizeAt]
  exact ⟨h.get user 136 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Deletion

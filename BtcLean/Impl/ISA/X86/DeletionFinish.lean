import BtcLean.Impl.ISA.X86.DeletionBlocks

/-!
  # The returns of FindAndDelete on x86-64

  When no opcode follows, the routine returns the script itself if it removed
  nothing. Otherwise it copies the remaining bytes and returns the buffer.

  Checked claims:
  * The flag selects the returned slice.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (word_value sliceOffset)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- The saved output slice during the last copy. -/
abbrev ending (buf : Word) (size k : Nat) : Fields :=
  [(104, 8, buf), (88, 8, word size), (80, 8, word k)]

variable {p : Permissions} {H : GoHeap} {sp g link src pat buf : Word}
  {depth size cap n k pos cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine removed nothing and returns the script. -/
theorem unchanged (h : Kept p H layout sp g depth I start first
      (testing buf size k pos false ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 527) sp g s) (none : s.regs 0 = -1) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧
      u.regs 0 = src ∧ u.regs 3 = word size ∧ u.regs 1 = word cap ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have flagAt : readLE s.mem (sp + 47) 1 = 0 := h.holds (47, 1, _) (by field_mem)
  have srcAt : readLE s.mem (sp + 128) 8 = src := h.holds (128, 8, _) (by field_mem)
  have sizeAt : readLE s.mem (sp + 136) 8 = word size := h.holds (136, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 144) 8 = word cap := h.holds (144, 8, _) (by field_mem)
  have link' : readLE s.mem (sp + 120#64) 8 = link := h.holds (120, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [none]
  rw [ite_eq_right (by decide)]
  go_step text run [flagAt]
  refine ⟨h.get user 47 1 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [srcAt, sizeAt, capAt, link']
  exact ⟨h.get user 128 8 (by decide), h.get user 136 8 (by decide), h.get user 144 8 (by decide),
    h.get user 112 8 (by decide), h.get user 120 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, by and_intros <;> trivial⟩

/-- The routine copies the remaining bytes. -/
theorem rest (h : Kept p H layout sp g depth I start first
      (testing buf size k pos true ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 527) sp g s) (none : s.regs 0 = -1)
    (order : pos ≤ size ∧ size ≤ cap ∧ cap < 2 ^ 63) (fits : k + (size - pos) ≤ size) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start first
        (ending buf size (k + (size - pos)) ++ args link src size cap pat n) cost q ∧
      Enters btcdAMD64MemmoveBase (here + 703) sp g q u ∧ u.regs 0 = buf + word k ∧
      u.regs 3 = src + word (if pos < cap then pos else 0) ∧ u.regs 1 = word (size - pos) := by
  have ex := code.1
  have text := code.now h.frame
  have flagAt : readLE s.mem (sp + 47) 1 = 1 := h.holds (47, 1, _) (by field_mem)
  have srcAt : readLE s.mem (sp + 128) 8 = src := h.holds (128, 8, _) (by field_mem)
  have sizeAt : readLE s.mem (sp + 136) 8 = word size := h.holds (136, 8, _) (by field_mem)
  have capAt : readLE s.mem (sp + 144) 8 = word cap := h.holds (144, 8, _) (by field_mem)
  have posAt : readLE s.mem (sp + 64) 8 = word pos := h.holds (64, 8, _) (by field_mem)
  have lenAt : readLE s.mem (sp + 48) 8 = word k := h.holds (48, 8, _) (by field_mem)
  have restAt : readLE s.mem (sp + 88) 8 = word (size - pos) := h.holds (88, 8, _) (by field_mem)
  have roomAt : readLE s.mem (sp + 56) 8 = word size := h.holds (56, 8, _) (by field_mem)
  have bufAt : readLE s.mem (sp + 96) 8 = buf := h.holds (96, 8, _) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [none]
  rw [ite_eq_right (by decide)]
  go_step text run [flagAt]
  refine ⟨h.get user 47 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [sizeAt, posAt]
  rw [word_value (by omega), word_value (by omega), ite_eq_right (by simp; omega)]
  refine ⟨h.get user 136 8 (by decide), h.get user 64 8 (by decide), ?_⟩
  have sum : word (size - pos) + word k = word (k + (size - pos)) := by rw [total, Nat.add_comm]
  go_step text run [lenAt, restAt, capAt, srcAt, roomAt, sum,
    sliceOffset (show pos ≤ cap by omega) order.2.2]
  rw [word_value (by omega), word_value (by omega), ite_eq_right (by simp; omega)]
  refine ⟨h.get user 48 8 (by decide), h.get user 88 8 (by decide), h.get user 144 8 (by decide),
    h.get user 128 8 (by decide), h.get user 56 8 (by decide), ?_⟩
  go_step text 674 run [bufAt]
  refine ⟨h.get user 96 8 (by decide), ?_⟩
  go_forget h (args link src size cap pat n)
  go_store user code h text run 104 8 buf rfl
  go_store user code h text run 88 8 (word size) rfl
  go_store user code h text run 80 8 (word (k + (size - pos))) rfl
  go_forget h (ending buf size (k + (size - pos)) ++ args link src size cap pat n)
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The routine returns the buffer. -/
theorem changed (h : Kept p H layout sp g depth I start first
      (ending buf size k ++ args link src size cap pat n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64FindAndDelete)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 703) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 128) g u ∧
      u.regs 0 = buf ∧ u.regs 3 = word k ∧ u.regs 1 = word size ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  have bufAt : readLE s.mem (sp + 104) 8 = buf := h.holds (104, 8, _) (by field_mem)
  have lenAt : readLE s.mem (sp + 80) 8 = word k := h.holds (80, 8, _) (by field_mem)
  have roomAt : readLE s.mem (sp + 88) 8 = word size := h.holds (88, 8, _) (by field_mem)
  have link' : readLE s.mem (sp + 120#64) 8 = link := h.holds (120, 8, link) (by field_mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [bufAt, lenAt, roomAt, link']
  exact ⟨h.get user 104 8 (by decide), h.get user 80 8 (by decide), h.get user 88 8 (by decide),
    h.get user 112 8 (by decide), h.get user 120 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, by and_intros <;> trivial⟩

end BtcLean.Impl.ISA.X86.Deletion

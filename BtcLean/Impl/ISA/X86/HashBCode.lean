import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.HandlePairs

/-!
  # The code of chainhash.HashB on x86-64

  HashB takes an array of 32 bytes from the heap, calls sha256.Sum256 for its
  argument and copies the digest from its frame to the array.

  Checked claims:
  * Each block ends at a call with the registers of that call, or at the
    return with a slice of the array.
-/

namespace BtcLean.Impl.ISA.X86.HashB

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64HashBBase

/-- The frame of the function and its three argument slots. -/
abbrev layout : Layout := ⟨72, 24⟩

/-- The saved argument. -/
abbrev saved (ptr len cap link : Word) : Fields :=
  [(96, 8, cap), (80, 8, ptr), (88, 8, len), (72, 8, link)]

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g o ptr len cap link : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The function saves its argument and asks for an array of 32 bytes. -/
theorem alloc (h : Kept p H layout sp g depth I start first [(72, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64HashB)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 72) g s) (r0 : s.regs 0 = ptr) (r3 : s.regs 3 = len)
    (r1 : s.regs 1 = cap) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved ptr len cap link) 0 m ∧
      Enters btcdAMD64NewObjectBase (here + 41) sp g m u ∧ u.regs 0 = btcdAMD64Bytes32TypeBase := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 72 64 [(72, 8, link)]
  go_put user code k text 88 8 len r3
  go_step text run []
  go_put user code k text 80 8 ptr r0
  go_step text run []
  go_put user code k text 96 8 cap r1
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2656224#64 = btcdAMD64Bytes32TypeBase by decide⟩

/-- The function hashes its argument. -/
theorem digest (h : Kept p H layout sp g depth I start first (saved ptr len cap link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64HashB)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 41) sp g s) (r0 : s.regs 0 = o) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(56, 8, o), (72, 8, link)] cost m ∧
      Enters btcdAMD64Sha256Base (here + 69) sp g m u ∧ u.regs 0 = ptr ∧ u.regs 3 = len ∧
      u.regs 1 = cap := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 56 8 o r0
  go_step text run [known% k 80 8 ptr, known% k 88 8 len, known% k 96 8 cap]
  go_forget k [(56, 8, o), (72, 8, link)]
  exact ⟨k.get user 80 8 (by decide), k.get user 88 8 (by decide), k.get user 96 8 (by decide),
    k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The four words of the digest at `a`. -/
abbrev words (m : Memory) (a : Word) : Fields :=
  [(24, 8, readLE m (a + word 24) 8), (16, 8, readLE m (a + word 16) 8),
    (8, 8, readLE m (a + word 8) 8), (0, 8, readLE m a 8)]

/-- The function copies the digest to the array and returns a slice of it. -/
theorem leave (b : Handles p H layout rs sp g depth I start first [(56, 8, o), (72, 8, link)] cost
      o 32 [] s.mem)
    (code : Linked p I start (here, btcdAMD64HashB)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 69) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧
      Handles p H layout rs sp g depth I start first [(72, 8, link)] cost o 32 (words s.mem sp)
        u.mem ∧
      u.regs 0 = o ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 := by
  have ex := code.1
  have k := (((b.stage.kept.peek 0 (by decide)).peek 8 (by decide)).peek 16 (by decide)).peek 24
    (by decide)
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have b := b.turn k
  go_step text run [known% k 56 8 o]
  refine ⟨k.get user 56 8 (by decide), by simpa [word] using k.get user 0 16 (by decide), ?_⟩
  refine b.pairBase user code (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q b text => ?_
  have k := b.stage.kept
  have third := k.holds (24, 8, readLE s.mem (sp + word 24) 8) (by field_mem)
  go_step text run [known% k 16 8 (readLE s.mem (sp + word 16) 8)]
  rw [show readLE q (sp + 24#64) 8 = _ from third]
  refine ⟨k.get user 16 16 (by decide), ?_⟩
  refine b.pair user code 16 24 rfl (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q b text => ?_
  have ret := b.stage.kept.holds (72, 8, link) (by field_mem)
  go_step text run [ret]
  have k := b.stage.kept
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (l' := [(72, 8, link)]) (by simp) fun _ mem => mem⟩

end BtcLean.Impl.ISA.X86.HashB

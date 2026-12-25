import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # The parts of btcd's EQUALVERIFY opcode on x86-64

  Checked claims:
  * The opcode calls the EQUAL opcode, and after nil it calls AbstractVerify
    with the same table entry.
  * It returns the result of that call.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64OpcodeEqualVerifyBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨48, 40⟩

/-- The words of the frame: the engine, the table entry and the return
address. -/
abbrev saved (vm op link : Word) : Fields := [(88, 8, vm), (56, 8, op), (48, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm op : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The opcode calls the EQUAL opcode. -/
theorem enter (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 48) g s) (r0 : s.regs 0 = op)
    (r6 : s.regs 6 = vm) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first (saved vm op link) 0
        m ∧
      Enters btcdAMD64OpcodeEqualBase (here + 37) sp g m u ∧ u.regs 6 = vm := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  go_put user code k text 64 8 (s.regs 3) rfl
  go_step text run [r0]
  go_put user code k text 56 8 (op) rfl
  go_step text run [r6]
  go_put user code k text 88 8 (vm) rfl
  go_step text run [r6]
  go_forget k (saved vm op link)
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r6⟩

/-- The opcode asks for the check of the answer. -/
theorem ask (h : Kept p H layout sp g depth I start first (saved vm op link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 37) sp g s) (r0 : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64AbstractVerifyBase (here + 62) sp g s.mem u ∧ u.regs 0 = op ∧
      u.regs 3 = vm := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 56 8 (op), known% k 88 8 (vm)]
  exact ⟨k.get user 56 8 (by decide), k.get user 88 8 (by decide), k.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode returns. -/
theorem leave (h : Kept p H layout sp g depth I start first (saved vm op link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 62) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [back]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.PayToHash.Verify

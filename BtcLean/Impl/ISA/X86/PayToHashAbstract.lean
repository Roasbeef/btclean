import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.PayToHashItem

/-!
  # The parts of btcd's AbstractVerify on x86-64

  Checked claims:
  * The routine asks PopBool for the answer and returns nil if it is true.
  * If it is false, the routine asks for the message and for a script error,
    and it returns the error.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Abstract

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64AbstractVerifyBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨72, 24⟩

/-- The words of the frame: the record of the opcode, the error code and the
return address. -/
abbrev saved (op code link : Word) : Fields := [(96, 8, code), (80, 8, op), (72, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm op err name len ptr size : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The routine asks for the answer. -/
theorem enter (h : Kept p H layout sp g depth I start first [(72, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 72) g s) (r0 : s.regs 0 = op)
    (r3 : s.regs 3 = vm) (r1 : s.regs 1 = err) (engine : UserSpan p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first (saved op err link) 0
        m ∧
      Enters btcdAMD64PopBoolBase (here + 42) sp g m u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 72 64 [(72, 8, link)]
  simp only [r0, r1, r3]
  go_put user code k text 80 8 (op) rfl
  go_step text run [r0, r1, r3]
  go_put user code k text 96 8 (err) rfl
  go_step text run [r0, r1, r3]
  exact ⟨engine, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- For a true answer the routine returns nil. -/
theorem pass (h : Kept p H layout sp g depth I start first (saved op err link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 42) sp g s)
    (answer : (s.regs 0).truncate 8 = 1#8) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 72#64) 8 = link := k.holds (72, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [answer]
  rw [ite_eq_right (by decide)]
  go_step text run [back]
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- For a false answer the routine asks for the message. -/
theorem message (h : Kept p H layout sp g depth I start first (saved op err link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 42) sp g s)
    (answer : (s.regs 0).truncate 8 = 0#8) (r3 : s.regs 3 = 0)
    (one : UserSpan p.readable (op + 8) 8 ∧ readLE s.mem (op + 8) 8 = name)
    (two : UserSpan p.readable (op + 16) 8 ∧ readLE s.mem (op + 16) 8 = len) :
    CheckedArrives p s fun u => Enters btcdAMD64ConcatString2Base (here + 93) sp g s.mem u ∧
      u.regs 0 = 0 ∧ u.regs 3 = name ∧ u.regs 1 = len ∧ u.regs 7 = btcdAMD64VerifyFailedBase ∧
      u.regs 6 = 7 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [answer]
  rw [ite_eq_left (by decide)]
  go_step text run [known% k 80 8 (op), one.2, two.2]
  exact ⟨k.get user 80 8 (by decide), one.1, two.1, k.below user deep, by dsimp only; decide, _,
    .refl, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    show here + 3277011#64 = btcdAMD64VerifyFailedBase by decide, rfl⟩

/-- The routine fills in the error and asks for its interface. -/
theorem fill (h : Kept p H layout sp g depth I start first (saved op err link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 93) sp g s) (r0 : s.regs 0 = ptr)
    (r3 : s.regs 3 = size) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        ([(56, 8, size), (48, 8, ptr), (40, 8, err)] ++ saved op err link) cost m ∧
      Enters btcdAMD64ConvTBase (here + 133) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 40 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 96 8 (err)]
  refine ⟨k.get user 96 8 (by decide), ?_⟩
  go_put user code k text 40 8 (err) rfl
  go_step text run [r0]
  go_put user code k text 48 8 (ptr) rfl
  go_step text run [r3]
  go_put user code k text 56 8 (size) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2831936#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The routine returns the error. -/
theorem fail {l : Fields} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (known : (72, 8, link) ∈ l)
    (code : Linked p I start (here, btcdAMD64AbstractVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 133) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.regs 3 = s.regs 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 72#64) 8 = link := k.holds (72, 8, link) known
  refine from_pc run.pc ?_
  go_step text run [back]
  exact ⟨k.get user 64 8 (by decide), k.get user 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.PayToHash.Abstract

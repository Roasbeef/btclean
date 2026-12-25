import BtcLean.Impl.ISA.X86.MultisigExtra

/-!
  # The errors of btcd's opcodeCheckMultiSig on x86-64 for bad operands

  Apart from the NULLDUMMY test the opcode can fail in ten places before the
  signature checks. In five of them it returns the error of a call that removes
  an operand. In the other five it makes a new script error, because a number is
  out of range or because there are too many operations.

  Checked claims:
  * In each of the ten places the opcode returns to its caller with an error
    that is not nil.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g link : Word}
  {depth cost off : Nat} {start first : Memory} {l : Segwit.Fields} {s : State}
  {f : Nat × Nat × Nat × Nat × Nat}

/-- The five places that make a script error. Each entry has the offset of the
code, the error code, the offset and the length of the message, and the offset
where the conversion returns. -/
def faults : List (Nat × Nat × Nat × Nat × Nat) :=
  [(262, 15, 3382239, 35, 325), (344, 17, 3320164, 22, 403), (422, 17, 3353084, 29, 485),
    (1116, 18, 3348296, 28, 1175), (1194, 18, 3366998, 32, 1253)]

/-- The words of the frame with the new error record. -/
abbrev faultWords (link : Word) (f : Nat × Nat × Nat × Nat × Nat) : Segwit.Fields :=
  [(576, 8, word f.2.2.2.1), (568, 8, here + word f.2.2.1), (560, 8, word f.2.1), (592, 8, link)]

/-- The opcode has filled the error record `f` and asks for the conversion. -/
def Asked (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (cost : Nat) (link : Word) (f : Nat × Nat × Nat × Nat × Nat)
    (s : State) : Prop :=
  CheckedArrives p s fun u => ∃ m,
    Kept p H layout sp g depth I start first (faultWords link f) cost m ∧
    Enters btcdAMD64ConvTBase (here + word f.2.2.2.2) sp g m u ∧
    u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 560

/-- The error for the operations of a script. -/
private theorem askOps (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 262) sp g s) :
    Asked p H sp g depth I start first cost link (262, 15, 3382239, 35, 325) s := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 560 8 (word 15) rfl
  go_step text run []
  go_put user code h text 568 8 (here + word 3382239) rfl
  go_step text run []
  go_put user code h text 576 8 (word 35) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The error for a number of keys above 20. -/
private theorem askMany (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 344) sp g s) :
    Asked p H sp g depth I start first cost link (344, 17, 3320164, 22, 403) s := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 560 8 (word 17) rfl
  go_step text run []
  go_put user code h text 568 8 (here + word 3320164) rfl
  go_step text run []
  go_put user code h text 576 8 (word 22) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The error for a negative number of keys. -/
private theorem askFew (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 422) sp g s) :
    Asked p H sp g depth I start first cost link (422, 17, 3353084, 29, 485) s := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 560 8 (word 17) rfl
  go_step text run []
  go_put user code h text 568 8 (here + word 3353084) rfl
  go_step text run []
  go_put user code h text 576 8 (word 29) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The error for more signatures than keys. -/
private theorem askMore (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 1116) sp g s) :
    Asked p H sp g depth I start first cost link (1116, 18, 3348296, 28, 1175) s := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 560 8 (word 18) rfl
  go_step text run []
  go_put user code h text 568 8 (here + word 3348296) rfl
  go_step text run []
  go_put user code h text 576 8 (word 28) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- The error for a negative number of signatures. -/
private theorem askLess (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 1194) sp g s) :
    Asked p H sp g depth I start first cost link (1194, 18, 3366998, 32, 1253) s := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code h text 560 8 (word 18) rfl
  go_step text run []
  go_put user code h text 568 8 (here + word 3366998) rfl
  go_step text run []
  go_put user code h text 576 8 (word 32) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2816384#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

/-- Each of the five places asks for the conversion of its error. -/
theorem askFault (h : Kept p H layout sp g depth I start first [(592, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (place : f ∈ faults) (run : Runs (here + word f.1) sp g s) :
    Asked p H sp g depth I start first cost link f s := by
  simp only [faults, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl | rfl
  · exact askOps h code user deep run
  · exact askMany h code user deep run
  · exact askFew h code user deep run
  · exact askMore h code user deep run
  exact askLess h code user deep run

/-- The opcode returns the new error. -/
theorem leaveFault (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (592, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (place : f ∈ faults)
    (run : Runs (here + word f.2.2.2.2) sp g s) :
    CheckedArrives p s fun u => (Runs link (sp + word 600) g u ∧ u.regs 0 ≠ 0) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have held : readLE s.mem (sp + 592#64) 8 = link := h.holds _ mem
  refine from_pc run.pc ?_
  simp only [faults, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl | rfl | rfl <;>
  · go_step text run []
    rw [held]
    exact ⟨h.get user 584 8 (by decide), h.get user 592 8 (by decide), canonical,
      rfl, rfl, run.thread, run.low, run.high⟩

/-- PopInt has returned an error, and the opcode returns it. -/
theorem leaveNumber (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (592, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (place : off ∈ [71, 965])
    (run : Runs (here + word off) sp g s) (bad : s.regs 3 ≠ 0) :
    CheckedArrives p s fun u => (Runs link (sp + word 600) g u ∧ u.regs 0 ≠ 0) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have held : readLE s.mem (sp + 592#64) 8 = link := h.holds _ mem
  refine from_pc run.pc ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run []
    rw [held]
    exact ⟨h.get user 584 8 (by decide), h.get user 592 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, bad⟩

/-- nipN has returned an error, and the opcode returns it. -/
theorem leaveItem (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (592, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (place : off ∈ [709, 1387, 1691])
    (run : Runs (here + word off) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => (Runs link (sp + word 600) g u ∧ u.regs 0 ≠ 0) ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have held : readLE s.mem (sp + 592#64) 8 = link := h.holds _ mem
  refine from_pc run.pc ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl | rfl <;>
  · go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run []
    rw [held]
    exact ⟨h.get user 584 8 (by decide), h.get user 592 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, bad⟩

end BtcLean.Impl.ISA.X86.Multisig

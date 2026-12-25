import BtcLean.Impl.ISA.X86.SigAddBuild

/-!
  # The verdict of btcd's CHECKSIGADD opcode on x86-64

  After the verify method the opcode pushes the number plus one, or it returns a
  script error for a wrong signature. For an empty signature it pushes the number
  itself. After the push the opcode returns without an error.

  Checked claims:
  * The opcode calls PushInt on the data stack with the number or its successor.
  * A wrong signature that is not empty is an error.
  * The return after the push restores the stack and gives the nil error.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link num : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : SigParse.Args}

/-- The return address of the push for the answer `bit`. -/
def pushed (bit : Bool) : Word := if bit then sigAdd + 946 else sigAdd + 1067

/-- The number that the opcode pushes for the answer `bit`. -/
def counted (num : Word) (bit : Bool) : Word := if bit then num + 1 else num

/-- The opcode calls PushInt with the count for the answer `bit`. -/
def Pushes (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : SigParse.Args) (link num : Word) (cost : Nat) (bit : Bool)
    (t : State) : Prop :=
  InAdd p H sp g depth I start first (Calls btcdAMD64PushIntBase (pushed bit) sp g)
      (kept q link num) cost t ∧
    t.regs 0 = q.vm + 288 ∧ t.regs 3 = counted num bit

/-- The answer true leads to the push of the next number. -/
theorem accept (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 918) sp g) (kept q link num) cost s)
    (at_ : s.regs 0 &&& 0xff = 1) :
    CheckedArrives p s (Pushes p H sp g depth I start first q link num cost true) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have one : (s.regs 0).truncate 8 = 1#8 := by
    revert at_
    bv_decide
  have count : readLE s.mem (sp + 376) 8 = num := h.locals.holds (376, 8, num) (by simp)
  have stack : readLE s.mem (sp + 688) 8 = q.vm + 288 :=
    h.locals.holds (688, 8, q.vm + 288) (by simp)
  x86_block text
  simp only [one]
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, count, stack]
  exact ⟨h.get user (q := 376) (by decide), h.get user (q := 688) (by decide),
    below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl, rfl⟩

/-- An empty signature leads to the push of the same number. -/
theorem skip (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 1046) sp g) (kept q link num) cost s) :
    CheckedArrives p s (Pushes p H sp g depth I start first q link num cost false) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have count : readLE s.mem (sp + 376) 8 = num := h.locals.holds (376, 8, num) (by simp)
  have stack : readLE s.mem (sp + 688) 8 = q.vm + 288 :=
    h.locals.holds (688, 8, q.vm + 288) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, count, stack]
  exact ⟨h.get user (q := 688) (by decide), h.get user (q := 376) (by decide),
    below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl, rfl⟩

/-- A wrong signature that is not empty is an error, which the opcode builds in
its frame. -/
theorem refuse (user : Canonical p) (code : Linked p I start addText) (deep : 8 ≤ depth)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 918) sp g) (kept q link num) cost s)
    (at_ : s.regs 0 &&& 0xff = 0) :
    CheckedArrives p s (Raises 1064 addArea p H sp g depth I start first (kept q link num) cost
      984 (sigAdd + 1018)) := by
  have run := h.run
  have seat := h.locals
  refine from_pc run.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  have zero : (s.regs 0).truncate 8 = 0#8 := by
    revert at_
    bv_decide
  x86_block text
  simp only [zero]
  rw [ite_eq_left (by decide)]
  error_step user run seat text code 984
  error_step user run seat text code 992
  error_step user run seat text code 1000
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), by change _ + _ = _; decide, rfl⟩

/-- The error of a wrong signature leaves the opcode. -/
theorem leaveRefusal (user : Canonical p) (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (Runs (sigAdd + 1018) sp g) (kept q link num) cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Fails 1024 sp g link t ∧ t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1016) 8 = link := h.locals.holds (1016, 8, link) (by simp)
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
    by change (_ + _ : Word) ≠ 0; decide⟩

/-- After the push the opcode returns the nil error. -/
theorem finish (user : Canonical p) (code : Linked p I start addText) (bit : Bool)
    (h : InAdd p H sp g depth I start first (Runs (pushed bit) sp g) (kept q link num) cost s)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs link (sp + word 1024) g t ∧ t.regs 0 = 0 ∧
      t.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 1016) 8 = link := h.locals.holds (1016, 8, link) (by simp)
  cases bit
  · change CheckedArrives p ⟨sigAdd + 1067, _, _, _, _⟩ _
    x86_block text
    simp only [run.stack]
    exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
      by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩
  change CheckedArrives p ⟨sigAdd + 946, _, _, _, _⟩ _
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 1008) (by decide), h.get user (q := 1016) (by decide),
    by erw [back]; exact canonical, ⟨back, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.SigAdd

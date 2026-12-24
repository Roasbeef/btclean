import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoType

/-!
  # The start of calcSignatureHash on x86-64

  btcd first looks at the base type of the hash type. SIGHASH_SINGLE without
  an output for the signed input gives a fixed hash. Every other case removes
  the separators from the script code and copies the transaction.

  Checked claims:
  * The routine saves the transaction, the index and the hash type.
  * It asks for the fixed hash exactly if SIGHASH_SINGLE has no output for the
    signed input.
  * It returns the number one in that case.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64CalcSignatureHashBase

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨240, 48⟩

/-- The return address, the hash type, the transaction and the index. -/
abbrev args (link tx : Word) (kind : BitVec 32) (index : Nat) : Fields :=
  [(240, 8, link), (272, 4, kind.zeroExtend 64), (280, 8, tx), (288, 8, word index)]

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr out : Word} {kind : BitVec 32}
  {depth index numOut size cost : Nat} {I : Word → Prop} {start mem : Memory} {l : Fields}
  {s : State}

/-- The routine saves its arguments. -/
private theorem prologue (h : Kept p H layout sp g depth I start mem [(240, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs here (sp + word 240) g s) (method : (s.regs 7).truncate 32 = kind)
    (txAt : s.regs 6 = tx) (indexAt : s.regs 8 = word index) :
    CheckedArrives p s fun u => Runs (here + 57) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧ u.regs 7 = s.regs 7 ∧
      u.regs 6 = tx ∧ u.regs 8 = word index ∧
      Kept p H layout sp g depth I start mem (args link tx kind index) 0 u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 240 + -112).toNat := by
    have := h.guard (k := 128) (by decide)
    rw [show sp + word 240 + -112 = sp + word 128 by rw [word, word]; bv_decide]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 240 - 8 = sp + word 232 := by rw [word, word]; bv_decide
  have down : sp + word 232 - 232 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 232 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down]
  refine h.put user code 248 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word]
  refine h.put user code 272 4 (x := kind.zeroExtend 64) (of_decide_eq_true rfl) (by decide)
    (fun q => (RV64.slot_four _ _ _).trans (by subst kind; bv_decide)) fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, txAt]
  go_put user code h text 280 8 tx rfl
  x86_block text 57
  simp only [zero_add_word, indexAt]
  go_put user code h text 288 8 (word index) rfl
  go_forget h (args link tx kind index)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, txAt,
    indexAt, h⟩

/-- The routine saves the base type and looks at it. -/
private theorem mode (h : Kept p H layout sp g depth I start mem (args link tx kind index) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 57) sp g s) (method : (s.regs 7).truncate 32 = kind) {pc : Word}
    (target : pc = if kind &&& 31 = 3 then here + 69 else here + 107) :
    CheckedArrives p s fun u => Runs pc sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧ u.regs 6 = s.regs 6 ∧ u.regs 8 = s.regs 8 ∧
      Kept p H layout sp g depth I start mem
        ((44, 4, (kind &&& 31).zeroExtend 64) :: args link tx kind index) 0 u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have base : ((s.regs 7 &&& 31).truncate 32).zeroExtend 64 = (kind &&& 31).zeroExtend 64 := by
    subst kind
    bv_decide
  go_step text run [base]
  go_half user code h text 44 (kind &&& 31)
  go_step text run []
  by_cases single : kind &&& 31 = 3
  · rw [ite_eq_right (by rw [single]; decide)]
    rw [ite_eq_left single] at target
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨target.symm, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, rfl, h⟩
  rw [ite_eq_left (by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    revert single
    generalize kind &&& 31 = k
    intro no eq
    exact no (by bv_decide))]
  rw [ite_eq_right single] at target
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨target.symm, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, rfl, h⟩

/-- The routine compares the index with the number of outputs. -/
private theorem compare
    (h : Kept p H layout sp g depth I start mem l cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (run : Runs (here + 69) sp g s) (txAt : s.regs 6 = tx) (indexAt : s.regs 8 = word index)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) (small : numOut < 2 ^ 63)
    (bound : index < 2 ^ 63) {pc : Word}
    (target : pc = if numOut ≤ index then here + 75 else here + 107) :
    CheckedArrives p s fun u => Runs pc sp g u ∧ u.regs = s.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have v1 : readLE _ (tx + 40) 8 = word numOut := (h.load head 40 8 (by decide)).trans many
  go_step text run [txAt, v1, indexAt]
  refine ⟨user.read (head.1.field 40 8 (by decide)), ?_⟩
  rw [word_signed small, word_signed bound]
  by_cases missing : numOut ≤ index
  · rw [ite_eq_right (by simp; omega)]
    rw [ite_eq_left missing] at target
    exact ⟨by dsimp only; decide, _, .refl,
      ⟨target.symm, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩
  rw [ite_eq_left (by simp; omega)]
  rw [ite_eq_right missing] at target
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨target.symm, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩

/-- The routine allocates the buffer of the fixed hash. -/
private theorem askOne (h : Kept p H layout sp g depth I start mem l cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 75) sp g s) :
    CheckedArrives p s fun u => Enters btcdAMD64NewObjectBase (here + 87) sp g s.mem u ∧
      u.regs 0 = GoType.hash.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2563840#64 = btcdAMD64SingleTypeBase)⟩

/-- The routine asks for the script code without separators. -/
private theorem askFilter (h : Kept p H layout sp g depth I start mem l cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 107) sp g s) :
    CheckedArrives p s fun u => Enters btcdAMD64RemoveOpcodeRawBase (here + 117) sp g s.mem u ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
      (u.regs 7).truncate 8 = (171 : BitVec 8) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    rfl, rfl, rfl, by simp [put_apply]⟩

/-- The start of a call that has no exceptional case. -/
theorem opening (h : Kept p H layout sp g depth I start mem [(240, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 240) g s)
    (method : (s.regs 7).truncate 32 = kind) (txAt : s.regs 6 = tx)
    (indexAt : s.regs 8 = word index) (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) (small : numOut < 2 ^ 63)
    (bound : index < 2 ^ 63) (regular : ¬(kind &&& 31 = 3 ∧ numOut ≤ index)) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start mem
        ((44, 4, (kind &&& 31).zeroExtend 64) :: args link tx kind index) 0 q ∧
      Enters btcdAMD64RemoveOpcodeRawBase (here + 117) sp g q u ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
      (u.regs 7).truncate 8 = (171 : BitVec 8) := by
  refine arrives_bind (prologue h code user run method txAt indexAt)
    fun t ⟨run, t0, t3, t1, t7, t6, t8, h⟩ => ?_
  refine arrives_bind (mode h code user run (by rw [t7, method]) rfl)
    fun v ⟨run, v0, v3, v1, v6, v8, h⟩ => ?_
  suffices last : ∀ w : State, Runs (here + 107) sp g w → w.regs = v.regs → w.mem = v.mem →
      CheckedArrives p w _ by
    by_cases single : kind &&& 31 = 3
    · rw [ite_eq_left single] at run
      refine arrives_bind (compare h code user run (v6.trans t6) (v8.trans t8) head many small
        bound (ite_eq_right fun missing => regular ⟨single, missing⟩).symm)
        fun w ⟨run, regs, mem_⟩ => ?_
      exact last w run regs mem_
    rw [ite_eq_right single] at run
    exact last v run rfl rfl
  intro w run regs mem_
  rw [← mem_] at h
  exact arrives_mono (askFilter h code user deep run) fun u ⟨at_, u0, u3, u1, u7⟩ =>
    ⟨_, h, at_, by rw [u0, regs, v0, t0], by rw [u3, regs, v3, t3], by rw [u1, regs, v1, t1], u7⟩

/-- The start of the exceptional case. -/
theorem missing (h : Kept p H layout sp g depth I start mem [(240, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 240) g s)
    (method : (s.regs 7).truncate 32 = kind) (txAt : s.regs 6 = tx)
    (indexAt : s.regs 8 = word index) (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) (small : numOut < 2 ^ 63)
    (bound : index < 2 ^ 63) (single : kind &&& 31 = 3) (few : numOut ≤ index) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start mem [(240, 8, link)] 0 q ∧
      Enters btcdAMD64NewObjectBase (here + 87) sp g q u ∧ u.regs 0 = GoType.hash.base := by
  refine arrives_bind (prologue h code user run method txAt indexAt)
    fun t ⟨run, _, _, _, t7, t6, t8, h⟩ => ?_
  refine arrives_bind (mode h code user run (by rw [t7, method]) (ite_eq_left single).symm)
    fun v ⟨run, _, _, _, v6, v8, h⟩ => ?_
  refine arrives_bind (compare h code user run (v6.trans t6) (v8.trans t8) head many small bound
    (ite_eq_left few).symm) fun w ⟨run, _, mem_⟩ => ?_
  go_forget h [(240, 8, link)]
  exact arrives_mono (askOne (mem_ ▸ h) code user deep run) fun u at_ => ⟨_, mem_ ▸ h, at_⟩

/-- The routine writes the number one to its new buffer and returns it. -/
theorem giveOne (h : Kept p H layout sp g depth I start mem [(240, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 87) sp g s) (at_ : s.regs 0 = out)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I out 32 s.mem)
    (free : ∀ i, i < 32 → ¬H.live mem (out + word i)) :
    CheckedArrives p s fun u => Runs link (sp + word 248) g u ∧ u.regs 0 = out ∧
      u.regs 3 = 32 ∧ u.regs 1 = 32 ∧ u.mem = storeLE 1 s.mem out 1 ∧
      Kept p H layout sp g depth I start mem [(240, 8, link)] cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [at_]
  have write : Changes [(out, 32)] s.mem (storeLE 1 s.mem out 1) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have h := h.object own free write
  have text := code.now h.frame
  dsimp only at text
  refine ⟨user.write (by simpa using own.write.field 0 1 (by decide)), ?_⟩
  have link' : readLE (storeLE 1 s.mem out 1) (sp + 240#64) 8 = link :=
    h.holds (240, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 232 8 (by decide), h.get user 240 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, at_, h⟩

end BtcLean.Impl.ISA.X86.Legacy

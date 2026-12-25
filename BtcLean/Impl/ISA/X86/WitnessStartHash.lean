import BtcLean.Impl.ISA.X86.GoPairs
import BtcLean.Impl.ISA.X86.HashRoutine
import BtcLean.Impl.ISA.X86.PayToHashSet
import BtcLean.Impl.ISA.X86.WitnessStartCode

/-!
  # The script of a script hash program on x86-64

  For a program of 32 bytes the last item of the witness is the script. The
  function hashes it and compares the digest with the program.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * A script of more than 10000 bytes and a wrong digest are errors.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

set_option maxRecDepth 32768

/-- The slice of the script in the frame of the function. -/
abbrev scripted (data room : Word) (len : Nat) (l : Fields) : Fields :=
  (152, 8, word len) :: (168, 8, room) :: (224, 8, data) :: l

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room : Word}
  {depth count n len : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : Setup}
  {l : Fields}

/-- The function loads the slice of the last item. -/
theorem loads (o : Opened p H sp g vm wit cap link depth count I start first v s)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (size : v.size = 32) (some' : count = n + 1) (few : count < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, layout.top⟩ s.mem (wit + word (24 * n)) 24)
    (header : SliceAt s.mem (wit + word (24 * n)) data (word len) room) :
    CheckedArrives p s fun u => Runs (here + word 608) sp g u ∧ u.mem = s.mem ∧
      u.regs 6 = word len ∧ u.regs 8 = data ∧ u.regs 2 = room := by
  obtain ⟨run, h, r0, r2, r6, r3, r1⟩ := o
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 608 run [r6, size]
  rw [ite_eq_left (by decide)]
  go_step text 608 run [r6, size]
  rw [ite_eq_right (by decide)]
  go_step text 608 run [r1]
  rw [ite_eq_right (by
    rw [show (0 : Word) = word 0 from rfl, word_test (by omega) 0 (by decide)]
    simpa using (show count ≠ 0 by omega))]
  go_step text 608 run [r1, r3, PayToHash.Set.slot_index]
  have at_ (off : Nat) (neg : Word) (eq : word (24 * count) + neg = word (24 * n) + word off) :
      wit + (word (24 * count) + neg) = wit + word (24 * n) + word off := by
    rw [eq, BitVec.add_assoc]
  have one := at_ 8 (-16) (by subst some'; simp only [word]; bv_omega)
  have zero := at_ 0 (-24) (by subst some'; simp only [word]; bv_omega)
  have two := at_ 16 (-8) (by subst some'; simp only [word]; bv_omega)
  have part (off : Nat) (le : off + 8 ≤ 24) := (user.read slot.1).field off 8 le
  rw [one, zero, two]
  exact ⟨part 8 (by decide), part 0 (by decide), part 16 (by decide), by dsimp only; decide, _,
    .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, header.2.1,
    header.1, header.2.2⟩

/-- The script is too long. -/
theorem lengthy (h : Kept p H layout sp g depth I start first l 0 s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (run : Runs (here + word 608) sp g s) (r6 : s.regs 6 = word len) (big : 10000 < len)
    (small : len < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + word 1139) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1139 run [r6]
  rw [ite_eq_left (by
    rw [show (10000 : Word) = word 10000 from rfl, PayToHash.Get.word_int (by decide),
      PayToHash.Get.word_int small]
    simpa using big)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- The function saves the slice of the script and asks for its hash. -/
theorem asks_hash {cost : Nat}
    (h : Kept p H layout sp g depth I start first (spilled vm wit cap link count) cost s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 608) sp g s) (r6 : s.regs 6 = word len)
    (r8 : s.regs 8 = data) (r2 : s.regs 2 = room) (fits : len ≤ 10000) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first
        (scripted data room len (spilled vm wit cap link count)) cost m ∧
      Enters btcdAMD64Sha256Base (here + word 659) sp g m u ∧ u.regs 0 = data ∧
      u.regs 3 = word len ∧ u.regs 1 = room := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r6]
  rw [ite_eq_right (by
    rw [show (10000 : Word) = word 10000 from rfl, PayToHash.Get.word_int (by decide),
      PayToHash.Get.word_int (by omega)]
    simpa using fits)]
  go_step text run [r8]
  go_put user code h text 224 8 data rfl
  go_step text run [r2]
  go_put user code h text 168 8 room rfl
  go_step text run [r6]
  go_put user code h text 152 8 (word len) rfl
  go_step text run [r6, r8, r2]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The function copies the digest twice. -/
theorem copies_digest
    (h : Kept p H layout sp g depth I start s.mem
      (scripted data room len (spilled vm wit cap link count)) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 659) sp g s) :
    CheckedArrives p s fun u => Runs (here + word 711) sp g u ∧
      Kept p H layout sp g depth I start s.mem
        (scripted data room len (spilled vm wit cap link count)) 0 u.mem ∧
      (∀ i < 32, u.mem (sp + word 106 + word i) = s.mem (sp + word i)) ∧
      u.regs 0 = sp + word 106 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have h := (((h.peek 24 (by decide)).peek 16 (by decide)).peek 8 (by decide)).peek 0 (by decide)
  generalize w0 : readLE s.mem (sp + word 0) 8 = x0 at h
  generalize w1 : readLE s.mem (sp + word 8) 8 = x1 at h
  generalize w2 : readLE s.mem (sp + word 16) 8 = x2 at h
  generalize w3 : readLE s.mem (sp + word 24) 8 = x3 at h
  have at0 : sp + word 0 = sp := BitVec.add_zero sp
  go_step text run [(congrArg (readLE s.mem · 8) at0).symm.trans (known% h 0 8 x0),
    known% h 8 8 x1]
  refine ⟨(congrArg (UserSpan p.readable · 16) at0).mp (h.get user 0 16 (by decide)), ?_⟩
  refine Kept.pair user h code 296 304 rfl (of_decide_eq_true rfl) (by decide) fun m1 h text => ?_
  go_step text run [known% h 16 8 x2, show readLE m1 (sp + 24#64) 8 = x3 from known% h 24 8 x3]
  refine ⟨h.get user 16 16 (by decide), ?_⟩
  refine Kept.pair user h code 312 320 rfl (of_decide_eq_true rfl) (by decide) fun m2 h text => ?_
  go_step text run [known% h 296 8 x0,
    show readLE m2 (sp + 304#64) 8 = x1 from known% h 304 8 x1]
  refine ⟨h.get user 296 16 (by decide), ?_⟩
  refine Kept.pair user h code 106 114 rfl (of_decide_eq_true rfl) (by decide) fun m3 h text => ?_
  go_step text 711 run [show readLE m3 (sp + 312#64) 8 = x2 from known% h 312 8 x2,
    show readLE m3 (sp + 320#64) 8 = x3 from known% h 320 8 x3]
  refine ⟨h.get user 312 16 (by decide), ?_⟩
  refine Kept.pair user h code 122 130 rfl (of_decide_eq_true rfl) (by decide) fun m4 h text => ?_
  have copied : ∀ i < 4, readLE m4 (sp + word 106 + word (8 * i)) 8 =
      readLE s.mem (sp + word (8 * i)) 8 := fun i lt => by
    interval_cases i <;> rw [BitVec.add_assoc]
    · exact (h.holds (106, 8, x0) (by simp)).trans w0.symm
    · exact (h.holds (114, 8, x1) (by simp)).trans w1.symm
    · exact (h.holds (122, 8, x2) (by simp)).trans w2.symm
    · exact (h.holds (130, 8, x3) (by simp)).trans w3.symm
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    h.forget fun q mem => by simp only [List.mem_cons] at mem ⊢; tauto,
    fun i lt => BitVec.add_assoc sp _ _ ▸ words_copied copied i lt, rfl⟩

/-- The function compares the copy with the program. -/
theorem asks_compare {cost : Nat}
    (h : Kept p H layout sp g depth I start first
      (scripted data room len (spilled vm wit cap link count)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 711) sp g s) (r0 : s.regs 0 = sp + word 106)
    (size : v.size = 32) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64MemEqualBase (here + word 746) sp g s.mem u ∧ u.regs 0 = sp + word 106 ∧
      u.regs 3 = v.data ∧ u.regs 1 = 32 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 392 8 vm, field% e 400 8 (word v.size), size]
  refine ⟨h.get user 392 8 (by decide), e.get user 400 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 392 8 vm, field% e 392 8 (v.data)]
  exact ⟨e.get user 392 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, rfl, rfl⟩

/-- The digest is not the program. -/
theorem differs (h : Kept p H layout sp g depth I start first l 0 s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram))
    (run : Runs (here + word 746) sp g s) (r0 : (s.regs 0).truncate 8 = 0) :
    CheckedArrives p s fun u => Runs (here + word 753) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 753 run [r0]
  rw [ite_eq_right (by decide)]
  go_step text 753 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- The digest is the program, so the function asks checkScriptParses. -/
theorem asks_parse {cost : Nat}
    (h : Kept p H layout sp g depth I start first
      (scripted data room len (spilled vm wit cap link count)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 746) sp g s) (r0 : (s.regs 0).truncate 8 = 1) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64CheckScriptParsesBase (here + word 872) sp g s.mem u ∧ u.regs 0 = 0 ∧
      u.regs 3 = data ∧ u.regs 1 = word len ∧ u.regs 7 = room := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_left (by decide)]
  go_step text run [known% h 392 8 vm, field% e 80 2 0, known% h 224 8 data,
    known% h 152 8 (word len), known% h 168 8 room]
  exact ⟨h.get user 392 8 (by decide), e.get user 80 2 (by decide), h.get user 224 8 (by decide),
    h.get user 152 8 (by decide), h.get user 168 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessStart

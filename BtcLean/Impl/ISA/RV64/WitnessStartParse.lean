import BtcLean.Impl.ISA.RV64.WitnessStartCode
import BtcLean.Impl.ISA.RV64.WitnessStartLayout

/-!
  # verifyWitnessProgram asks whether the script parses on RV64

  Checked claims:
  * `parsesKey`, `parsesHash`: the function calls checkScriptParses for the key hash
    script or for the last item of the witness.
  * `unparsed`: it returns the error of the parser.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f link vm ptr len cap : Word}
  {q : ListSite}

/-- The version of the output script can be read. -/
private theorem version_read (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0) :
    DataAccess p.readable (vm + 80) 2 := by
  refine ⟨?_, engine.field 80 2 (by decide)⟩
  rw [BitVec.toNat_add, show (80 : Word).toNat = 80 from rfl]
  omega

/-- The function keeps the last item in its registers and calls the parser. -/
theorem parsesHash (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (low : Span p.readable f 432) (even : f.toNat % 8 = 0) (saved : readLE m (f + 392) 8 = vm)
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (version : readLE m (vm + 80) 2 = 0) (one : readLE m (f + 232) 8 = ptr)
    (two : readLE m (f + 160) 8 = len) (three : readLE m (f + 176) 8 = cap) :
    CheckedArrives p ⟨verify + word 672, r, m⟩ fun t =>
      t.pc = btcdRV64CheckScriptParsesBase ∧ t.regs 1 = verify + word 688 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = ptr ∧ t.regs 12 = len ∧ t.regs 13 = cap ∧
        t.mem = m := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 432) (mod : o.toNat % 8 = 0) :
      DataAccess p.readable (f + o) 8 := Spend.rvSlot low even fits (by decide) mod
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 672 16
  simp only [stack, saved, version, one, two, three]
  refine ⟨slot _ (by decide) (by decide), version_read engine lined,
    slot _ (by decide) (by decide), slot _ (by decide) (by decide),
    slot _ (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function keeps the key hash script in its frame and calls the parser. -/
theorem parsesKey (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (low : Span p.readable f 432) (write : Span p.writable f 432) (even : f.toNat % 8 = 0)
    (saved : readLE m (f + 392) 8 = vm) (engine : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) (away : DisjointRead f 432 (vm + 80) 2)
    (version : readLE m (vm + 80) 2 = 0)
    (one : r 10 = ptr) (two : r 11 = len) (three : r 12 = cap) (nil : r 13 = 0) :
    CheckedArrives p ⟨verify + word 100, r, m⟩ fun t =>
      t.pc = btcdRV64CheckScriptParsesBase ∧ t.regs 1 = verify + word 128 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = ptr ∧ t.regs 12 = len ∧ t.regs 13 = cap ∧
        t.mem = puts m f [(192, 8, cap), (184, 8, len), (240, 8, ptr)] := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 432) (mod : o.toNat % 8 = 0) :
      DataAccess p.readable (f + o) 8 := Spend.rvSlot low even fits (by decide) mod
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 100 28
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack, store64]
  row_store write even
  simp only [stack, store64]
  row_store write even
  simp only [stack, store64]
  row_store write even
  simp only [stack, one, two, three]
  have gap (o d : Nat) (apart : o + 8 ≤ d ∨ d + 8 ≤ o) (one : o + 8 ≤ 432) (two : d + 8 ≤ 432)
      (q : Memory) (v : Word) : readLE (storeLE 8 q (f + word d) v) (f + word o) 8 =
        readLE q (f + word o) 8 :=
    (Segwit.gap_disjoint (by omega) (by omega) (by omega)).read_store _ _
  have clear (d : Nat) (two : d + 8 ≤ 432) (q : Memory) (v : Word) :
      readLE (storeLE 8 q (f + word d) v) (vm + 80) 2 = readLE q (vm + 80) 2 :=
    (away.storeField d 8 two).read_store _ _
  have vmIs : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (f + 192) cap) (f + 184) len) (f + 240)
      ptr) (f + 392) 8 = vm :=
    (gap 392 240 (by decide) (by decide) (by decide) _ _).trans
      ((gap 392 184 (by decide) (by decide) (by decide) _ _).trans
        ((gap 392 192 (by decide) (by decide) (by decide) _ _).trans saved))
  have zero : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (f + 192) cap) (f + 184) len) (f + 240)
      ptr) (vm + 80) 2 = 0 :=
    (clear 240 (by decide) _ _).trans ((clear 184 (by decide) _ _).trans
      ((clear 192 (by decide) _ _).trans version))
  simp only [vmIs, zero]
  refine ⟨slot _ (by decide) (by decide), version_read engine lined, ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function returns the error of the parser. -/
theorem unparsed (which : q = keySite ∨ q = hashSite)
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f) (bad : r 10 ≠ 0)
    (home : readLE m f 8 = link) (back : link &&& ~~~1 = link) (read : Span p.readable f 432)
    (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word q.parsed, r, m⟩ := by
  rcases which with rfl | rfl
  · have jump : CheckedArrives p ⟨verify + word 128, r, m⟩ (· = ⟨verify + word 290, r, m⟩) := by
      numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 128 4
      rw [ite_eq_left (by simpa using bad)]
      subst eq
      exact ⟨_, .refl, rfl⟩
    refine jump.next ?_
    rintro _ rfl
    subst home
    numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 290 8
    rw [stack]
    have load := slot_first 8 read align (by decide) (by decide)
    subst eq
    exact ⟨load, back, rfl, trivial, bad, trivial⟩
  · have jump : CheckedArrives p ⟨verify + word 688, r, m⟩ (· = ⟨verify + word 854, r, m⟩) := by
      numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 688 4
      rw [ite_eq_left (by simpa using bad)]
      subst eq
      exact ⟨_, .refl, rfl⟩
    refine jump.next ?_
    rintro _ rfl
    exact (ending run).bad image stack bad home back read align

end BtcLean.Impl.ISA.RV64.WitnessStart

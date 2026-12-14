import BtcLean.Impl.ISA.X86.BuildWitnessCall

/-!
  # The x86-64 unexpected witness branch

  After IsWitnessProgram returns false, the helper reads the engine's
  P2SH marker. A clear marker skips redeem script extraction. With
  a nonempty witness, the helper prepares error 63 and calls convT.

  Checked claims:
  * The conversion uses the concrete type and three-word error value.
  * The method's saved base pointer and return link survive the stores.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The typed conversion request carries error 63, and the saved
base pointer and link remain available above the local error. -/
def Request (m : Memory) (sp fs g : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp ∧ s.regs 14 = g ∧ s.fsBase = fs ∧
  s.regs 46 = 0 ∧ s.regs 47 = 0 ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
  s.regs 3 = sp + 64 ∧ Framed m s.mem sp 161 ∧
  readLE s.mem sp 8 = btcdAMD64BuildWitnessProgramBase + 565 ∧
  readLE s.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
  readLE s.mem (sp + 96) 8 = readLE m (sp + 96) 8 ∧
  Spend.ErrorAt s.mem (sp + 64) 63 0xad21c8 40

/-- After the recognizer returns false, an unmarked engine and
a nonempty witness reach the linked conversion of ErrWitnessUnexpected. -/
theorem request (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (no : r 0 = 0) (engine : readLE m (sp + 104) 8 = vm)
    (marker : UserSpan p.readable (vm + 82) 1) (plain : readLE m (vm + 82) 1 = 0)
    (witness : readLE m (sp + 160) 1 = 1) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩
      (Request m sp fs (r 14)) := by
  have safe := textAway write ex
  have initial : Framed m m sp 161 := fun _ _ _ => rfl
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  erw [engine]
  refine ⟨Spend.xSlot read (by decide), marker, ?_⟩
  rw [plain, ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  erw [witness]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [zeroAdd, stack, BitVec.add_assoc,
      BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image framed
    x86_block image
  simp only [zeroAdd, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  apply continueWrite mapped safe
  · exact Framed.write (by decide) (by assumption)
  intro image framed
  refine ⟨by change btcdAMD64ConvTBase.toNat < 2 ^ 47; decide,
    _, .refl, rfl, BitVec.add_zero _, rfl, rfl, lo, hi, rfl, rfl, framed, ?_, ?_⟩
  · dsimp only
    rw [BitVec.add_zero]
    exact Scan.read_eight ..
  dsimp only
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  decide

end BtcLean.Impl.ISA.X86.BuildWitness

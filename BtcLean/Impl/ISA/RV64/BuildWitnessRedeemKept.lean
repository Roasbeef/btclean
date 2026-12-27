import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.RV64.BuildWitnessNative
import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemAccess

/-!
# The saved words for the search in a P2SH input on RV64

btcd's `buildWitnessProgram` saves its arguments in its stack frame. It reads them again
after its calls.

Checked claims:

* `Kept.after`: the calls write below the saved arguments.
* `Methods.after`: writes to the stack area keep the code of the function and of
  `IsWitnessProgram`.
* `callTestInput`: at the first call the arguments are saved.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {sp vm ptr len cap ra bit base : Word} {n : Nat}

/-- The words in the frame of the function that it reads after its calls. The byte
for the witness is `bit`. -/
def Kept (m : Memory) (sp vm ptr len cap ra bit : Word) : Prop :=
  readLE m sp 8 = ra ∧ readLE m (sp + 96) 8 = vm ∧ readLE m (sp + 104) 8 = ptr ∧
  readLE m (sp + 112) 8 = len ∧ readLE m (sp + 120) 8 = cap ∧ readLE m (sp + 152) 1 = bit

/-- The calls of the function write below the saved arguments. -/
theorem Kept.after (h : Kept m sp vm ptr len cap ra bit)
    (framed : Framed m out (lowest sp) 416) (link : readLE out sp 8 = readLE m sp 8) :
    Kept out sp vm ptr len cap ra bit := by
  have far (off : Word) (n : Nat) (off' : Word) (eq : 352 + off = off')
      (apart : DisjointRead (lowest sp + 0#64) 416 (lowest sp + off') n) :
      readLE out (sp + off) n = readLE m (sp + off) n := by
    conv_lhs => rw [← (lowest_at sp).1]
    conv_rhs => rw [← (lowest_at sp).1]
    rw [BitVec.add_assoc, eq]
    rw [BitVec.add_zero] at apart
    exact framed _ _ apart
  exact ⟨link.trans h.1, (far 96 8 448 rfl (DisjointRead.atOffsets _ (by decide))).trans h.2.1,
    (far 104 8 456 rfl (DisjointRead.atOffsets _ (by decide))).trans h.2.2.1,
    (far 112 8 464 rfl (DisjointRead.atOffsets _ (by decide))).trans h.2.2.2.1,
    (far 120 8 472 rfl (DisjointRead.atOffsets _ (by decide))).trans h.2.2.2.2.1,
    (far 152 1 504 rfl (DisjointRead.atOffsets _ (by decide))).trans h.2.2.2.2.2⟩

/-- The code of the function and of `IsWitnessProgram`. -/
def Methods (p : Permissions) (m : Memory) : Prop :=
  (Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m ∧
    TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size) ∧
  Mapped btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram m ∧
    TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size

/-- Writes to a stack area keep the code. -/
theorem Methods.after (h : Methods p m) (write : Span p.writable base n)
    (framed : Framed m out base n) : Methods p out :=
  ⟨⟨framed.mapped (FinalData.textAway write h.1.2.2) h.1.1, h.1.2⟩,
    framed.mapped (FinalData.textAway write h.2.2.2) h.2.1, h.2.2⟩

/-- At its first call the function has saved its arguments. -/
theorem callTestInput (code : Methods p m) (write : Span p.writable sp 153)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 88)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) (witness : r 17 = r 17 &&& 1) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ (fun s =>
      s.pc = btcdRV64IsWitnessProgramBase ∧ s.regs 1 = btcdRV64BuildWitnessProgramBase + 90 ∧
      s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = r 14 ∧ s.regs 11 = r 15 ∧
      Framed m s.mem sp 153 ∧ readLE s.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
      Kept s.mem sp (r 10) (r 11) (r 12) (r 13) (r 1) (r 17)) := by
  obtain ⟨⟨mapped, ex⟩, -⟩ := code
  have safe := FinalData.textAway write ex.2
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 2
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
    simp (config := { failIfUnchanged := false }) only [stack, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 8
    simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i final done
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl, done, ?_⟩
  · simp [put_apply, BitVec.reduceAdd]
  dsimp only [Kept]
  have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
  rw [atBase]
  simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
    Scan.read_eight, true_and]
  rw [Taproot.read_low]
  generalize r 17 = x at witness ⊢
  bv_decide

end BtcLean.Impl.ISA.RV64.BuildWitness

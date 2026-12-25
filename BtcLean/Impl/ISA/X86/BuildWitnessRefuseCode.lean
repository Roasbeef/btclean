import BtcLean.Impl.ISA.X86.BuildWitnessRefusal

/-!
  # The blocks of btcd's buildWitnessProgram that refuse a spend on x86-64

  Each block builds an error in the frame and asks the runtime to copy it.

  Checked claims:
  * A native witness program with a nonempty input script leads to the first error.
  * A redeem script that is a witness program leads to the second error if its push
    has another length than the input script, or if the bytes differ.
  * A witness without a witness program leads to the third error.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp fs len : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The rest of a block: three stores for the error, and the call of the runtime. -/
local macro "ask_error " mapped:ident safe:ident write:ident stack:ident lo:ident hi:ident :
    tactic => `(tactic| (
  have initial : Framed m m sp 161 := fun _ _ _ => rfl
  iterate 3
    simp (config := { failIfUnchanged := false }) only [zeroAdd, $stack:ident, BitVec.add_assoc,
      BitVec.reduceAdd]
    refine ⟨Spend.xSlot $write (by decide), ?_⟩
    apply continueWrite $mapped $safe
    · exact Framed.write (by decide) (by assumption)
    intro image framed
    x86_block image
  simp only [zeroAdd, $stack:ident, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot $write (by decide), ?_⟩
  apply continueWrite $mapped $safe
  · exact Framed.write (by decide) (by assumption)
  intro image framed
  refine ⟨by change btcdAMD64ConvTBase.toNat < 2 ^ 47; decide,
    _, .refl, rfl, BitVec.add_zero _, rfl, rfl, $lo, $hi, rfl, rfl, framed, ?_, ?_⟩
  · dsimp only
    rw [BitVec.add_zero]
    exact Scan.read_eight ..
  dsimp only [Refusal.code, Refusal.text, Refusal.size]
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  decide))

/-- A native witness program needs an empty input script. -/
theorem refuseNative
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (yes : r 0 = 1) (given : readLE m (sp + 120#64) 8 ≠ 0)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩
      (Asks .malleated m sp fs (r 14)) := by
  have safe := textAway write ex
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by simpa using given)]
  x86_block mapped
  ask_error mapped safe write stack lo hi

/-- The push of the redeem script has another length than the input script. -/
theorem refuseLength
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (nil : r 7 = 0) (size : readLE m (sp + 120#64) 8 = len)
    (differ : r 3 ≠ len) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 372, r, f, m, fs⟩
      (Asks .wrapped m sp fs (r 14)) := by
  have safe := textAway write ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, size]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simpa using differ)]
  iterate 3 x86_block mapped
  ask_error mapped safe write stack lo hi

/-- The push of the redeem script has other bytes than the input script. -/
theorem refuseBytes
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (no : (r 0).truncate 8 = 0) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 406, r, f, m, fs⟩
      (Asks .wrapped m sp fs (r 14)) := by
  have safe := textAway write ex
  x86_block mapped
  rw [ite_eq_left (by rw [no]; decide)]
  x86_block mapped
  ask_error mapped safe write stack lo hi

/-- There is a witness, but the search found no witness program. -/
theorem refuseWitness
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (none : r 0 = 0) (witness : readLE m (sp + 160#64) 1 = 1)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 501, r, f, m, fs⟩
      (Asks .unexpected m sp fs (r 14)) := by
  have safe := textAway write ex
  x86_block mapped
  rw [none, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  erw [witness]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  ask_error mapped safe write stack lo hi

end BtcLean.Impl.ISA.X86.BuildWitness

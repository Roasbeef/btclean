import BtcLean.Impl.ISA.RV64.BuildWitnessCheck

/-!
  # The RV64 buildWitnessProgram prologue and nested call

  The helper borrows 88 bytes below NewEngine's stack pointer.
  It also uses the outgoing slots from 8 through 64 above that
  pointer. The caller's saved return word sits between the two.

  Checked claims:
  * The stack guard and represented arguments lead to the linked
    IsWitnessProgram call on the complete locking script slice.
  * The saved links, receiver and witness-presence byte survive
    until the call. All writes stay within the two stack regions.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

/-- The helper's saved link, caller's link, receiver and the
witness presence byte remain available after the nested call. -/
def SavedWith (present : Bool) (m heap : Memory) (sp vm ra : Word) : Prop :=
  Framed m heap sp 153 ∧ readLE heap sp 8 = ra ∧
    readLE heap (sp + 88) 8 = readLE m (sp + 88) 8 ∧
    readLE heap (sp + 96) 8 = vm ∧ readLE heap (sp + 152) 1 = if present then 1 else 0

/-- The helper's saved link, caller's link, receiver and the
nonempty witness marker remain available after the nested call. -/
def Saved (m heap : Memory) (sp vm ra : Word) : Prop :=
  SavedWith true m heap sp vm ra

/-- The linked call enters IsWitnessProgram with an exact copy
of the locking slice, its link and the spilled witness byte. -/
def AtTestWith (present : Bool) (m : Memory) (sp : Word) (r : Nat → Word) (s : State) : Prop :=
  s.pc = btcdRV64IsWitnessProgramBase ∧ s.regs 1 = btcdRV64BuildWitnessProgramBase + 90 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = r 14 ∧ s.regs 11 = r 15 ∧
  s.regs 12 = r 16 ∧ SavedWith present m s.mem sp (r 10) (r 1)

/-- The linked call enters IsWitnessProgram with an exact copy
of the locking slice when witness data is present. -/
def AtTest (m : Memory) (sp : Word) (r : Nat → Word) (s : State) : Prop :=
  AtTestWith true m sp r s

/-- After a write inside the helper frame the next block uses
the same linked image and the extended write bound. -/
theorem continueWrite {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (frame : Framed m heap sp 153)
    (run : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram heap →
      Framed m heap sp 153 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

/-- Resume checked execution after a store within the helper frame. -/
scoped macro "rv_witness_store " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply continueWrite $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- With sufficient stack, buildWitnessProgram spills its arguments
and calls IsWitnessProgram with the three locking slice words. -/
theorem callTestWith (present : Bool)
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 88) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (witness : r 17 = if present then 1 else 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ (AtTestWith present m sp r) := by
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
    simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd, store64, witness]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i final done
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, done, ?_⟩
  · simp [put_apply, BitVec.reduceAdd]
  dsimp only
  have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
  rw [atBase]
  simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
    Scan.read_eight, true_and]
  cases present <;> simp [readByte, storeLE]

/-- With nonempty witness data, buildWitnessProgram spills its arguments
and calls IsWitnessProgram with the three locking slice words. -/
theorem callTest (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 88) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) (witness : r 17 = 1) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ (AtTest m sp r) :=
  callTestWith true mapped ex safe write aligned stack guard room witness

end BtcLean.Impl.ISA.RV64.BuildWitness

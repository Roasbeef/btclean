import BtcLean.Impl.ISA.LedgerFixture
import BtcLean.Impl.ISA.X86.ModelTaprootMemory

/-!
  # The fetchers of the caller of NewEngine in the example on x86-64

  The caller of NewEngine can pass nil for the source of spent outputs, a fetcher that returns
  one record, or a fetcher that knows the output of every input. The third one serves a caller
  without cached hashes. Its records lie above the witness.

  Checked claims:
  * The parts of the third fetcher do not overlap, and they change only the two arguments of the
    caller and the area above the witness.
  * The caller passes this fetcher on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.LedgerFixture (finder)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.WitnessFixture (Room)

/-- The address of the method table of the fetcher for all spent outputs. -/
def shelf : Word := 0x7f8000000000

/-- The arguments of the caller for spent outputs. -/
inductive Given where
  /-- The caller passes nil. -/
  | none
  /-- A fetcher for these outputs that always returns the record of the signed input. The second
  part is the amount of this input. -/
  | one (one : List TxOut × Word)
  /-- A fetcher that finds the output of every input. -/
  | every (outs : List TxOut)

/-- The bytes of the fetcher for all spent outputs, and its two words on the stack. -/
def shelved (outs : List TxOut) : List Segment :=
  .field (old + 208) shelf :: .field (old + 216) (finder shelf) ::
    LedgerFixture.parts shelf Services.searchAt 0x2000 outs

/-- The bytes behind the fetcher. The output script has `size` bytes. A fetcher for all outputs
needs space for its records. -/
def Given.parts (given : Given) (body : TxBody) (size : Word) : List Segment :=
  match given with
  | .none => []
  | .one single => coined body single.1 single.2 size
  | .every outs => if LedgerFixture.Room shelf outs then shelved outs else []

variable {body : TxBody} {x size : Word} {items : List (List UInt8)} {outs : List TxOut}
  {given : Given} {m : Memory}

/-- The segments follow each other. -/
private theorem shelved_ordered (r : LedgerFixture.Room shelf outs) :
    Segment.ordered 0x7d00000000d0 (shelved outs) = true := by
  have one : (old + 208).toNat = 0x7d00000000d0 := by decide
  have two : (old + 216).toNat = 0x7d00000000d8 := by decide
  have rest := LedgerFixture.ordered (lower := 0x7d00000000e0) (method := Services.searchAt)
    (tx := 0x2000) r (by decide)
  simp only [shelved, Segment.ordered, Segment.field, one, two, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨by omega, by omega, rest⟩

/-- The segments change neither the memory below the caller's frame nor the witness. -/
private theorem shelved_outside (r : LedgerFixture.Room shelf outs)
    (away : x.toNat < 0x7d00000000d0 ∨ 0x7d00000000e0 ≤ x.toNat ∧ x.toNat < 0x7f8000000000) :
    Segment.loadWith m (shelved outs) x = m x := by
  refine Segment.outsideWith fun part mem => ?_
  have base : shelf.toNat = 0x7f8000000000 := rfl
  have := x.isLt
  rcases List.mem_cons.mp mem with rfl | mem
  · change 8 ≤ (x - (old + 208)).toNat
    rw [BitVec.toNat_sub, show (old + 208).toNat = 0x7d00000000d0 by decide]
    omega
  rcases List.mem_cons.mp mem with rfl | mem
  · change 8 ≤ (x - (old + 216)).toNat
    rw [BitVec.toNat_sub, show (old + 216).toNat = 0x7d00000000d8 by decide]
    omega
  exact LedgerFixture.outside r (by omega) part mem

/-- The parts for spent outputs change only the two arguments for the fetcher, and bytes behind
the cached hashes and behind the witness. -/
theorem given_outside (r : Room ledge items) (away : x.toNat < 0x7d00000000d0 ∨
      0x7d00000000e0 ≤ x.toNat ∧ x.toNat < 0x7e0008000060 ∨
        0x7e0008010000 ≤ x.toNat ∧ x.toNat < 0x7f8000000000) :
    Segment.loadWith m (given.parts body size) x = m x := by
  cases given with
  | none => rfl
  | one one => exact coined_outside r (away.imp_right (.imp_right And.left))
  | every outs =>
    unfold Given.parts
    dsimp only
    split
    · exact shelved_outside ‹_› (by omega)
    · rfl

/-- The items of the witness are still there. -/
theorem given_witness (r : Room ledge items)
    (there : WitnessFixture.Installed ledge body items m) :
    WitnessFixture.Installed ledge body items
      (Segment.loadWith m (given.parts body size)) := fun seg mem j lt =>
  (given_outside r (witness_away r mem lt)).trans (there seg mem j lt)

/-- The parts of the fetcher for all spent outputs are there. -/
theorem given_shelved (r : LedgerFixture.Room shelf outs) :
    LedgerFixture.Installed shelf Services.searchAt 0x2000 outs
      (Segment.loadWith m ((Given.every outs).parts body size)) := by
  unfold Given.parts
  dsimp only
  rw [ite_eq_left r]
  exact fun _ mem j lt => Segment.installedWith (shelved_ordered r) (.tail _ (.tail _ mem)) j lt

/-- The caller passes this fetcher on the stack. -/
theorem given_finder (r : LedgerFixture.Room shelf outs) :
    readLE (Segment.loadWith m ((Given.every outs).parts body size)) (old + 208) 8 = shelf ∧
      readLE (Segment.loadWith m ((Given.every outs).parts body size)) (old + 216) 8 =
        finder shelf := by
  unfold Given.parts
  dsimp only
  rw [ite_eq_left r]
  exact ⟨Segment.readFieldWith (i := 0) (shelved_ordered r) rfl,
    Segment.readFieldWith (i := 1) (shelved_ordered r) rfl⟩

end BtcLean.Impl.ISA.X86.Model

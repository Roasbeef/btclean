import BtcLean.Impl.ISA.Core.WitnessLoader
import BtcLean.Impl.ISA.RV64.CoreThrowLoaded

/-!
  # One concrete memory with a witness on RV64

  The caller's memory has the transaction, a checker with prepared hashes,
  all witness items and the parts of an exception for a number that is too
  long. The program image is loaded over it.

  Checked claims:
  * The loader leaves the checker, the hashes and the items as they are, for
    every transaction and every witness within the size limits.
  * The transaction and all other data of the caller above it stay as they
    are.
  * The functions for witness programs are mapped and can be executed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core.Legacy (Installed)
open BtcLean.Impl.ISA.Core.WitnessLoader (WitnessLimits dataOrdered dataParts dataPlace)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {body : TxBody} {i : Nat}
  {coin : Coin} {items : List (List UInt8)} {table x : Word}

/-- The method table of the checker. -/
def methods : Word := coreRV64TransactionCheckerVTableBase + 16

/-- The caller's memory with the transaction, the witness and the parts of an
exception. The method table of the checker is at `table`. -/
def witnessedBy (table : Word) (body : TxBody) (i : Nat) (coin : Coin)
    (items : List (List UInt8)) : Memory :=
  thrown (Segment.loadWith (Core.Legacy.image body i coin) (dataParts table body i coin items))

/-- The same with the checker of the generic class. -/
def witnessed (body : TxBody) (i : Nat) (coin : Coin) (items : List (List UInt8)) : Memory :=
  witnessedBy methods body i coin items

/-- The segment ends before the data of the witness. -/
private def below (s : Segment) : Bool := decide (s.start.toNat + s.size ≤ 0x3500000)

/-- Every segment of the loader does. -/
private theorem partsBelow (small : pk.length ≤ 10000) : (parts empty pk).all below = true := by
  have within : 6 < (parts empty pk).length := by
    rw [show (parts empty pk).length = (parts true []).length from rfl]
    decide
  have before : ((parts empty pk).take 6).all below = true := by
    change ((parts empty []).take 6).all below = true
    cases empty <;> decide +kernel
  have after : ((parts empty pk).drop 7).all below = true := by
    change ((parts true []).drop 7).all below = true
    decide +kernel
  rw [← List.take_append_drop 6 (parts empty pk), List.drop_eq_getElem_cons within,
    show (parts empty pk)[6] = .image 0x10000 (pk.map UInt8.toBitVec).toArray from rfl,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, below, decide_eq_true_eq, Segment.image,
    List.size_toArray, List.length_map]
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- The loader keeps the caller's bytes above its segments. -/
theorem free (small : pk.length ≤ 10000) (low : 0x3600000 ≤ x.toNat) :
    memory m empty sig pk x = m x := by
  have page : ¬(x - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  refine (Core.LongUnlock.kept ⟨by omega, by omega, by omega⟩).trans
    ((ite_eq_right page).trans (Segment.outsideWith fun s mem => ?_))
  have := of_decide_eq_true (List.all_eq_true.mp (partsBelow small) s mem)
  rw [BitVec.toNat_sub]
  omega

/-- The caller's data above the transaction are there after the loader has
run. -/
theorem suppliedData {ls : List Segment} (small : pk.length ≤ 10000) (data : Installed m ls)
    (place : ∀ s ∈ ls, 0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x90000000) :
    Installed (memory m empty sig pk) ls := by
  intro s mem j lt
  have := place s mem
  refine (free small ?_).trans (data s mem j lt)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The caller's transaction stays as it is. -/
theorem suppliedKeeps (small : pk.length ≤ 10000)
    (keep : Keeps Core.Legacy.region (Core.Legacy.image body i coin) m) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin) (memory m empty sig pk) :=
  fun a inside => (Core.LongUnlock.keeps (Core.Legacy.Loader.keeps (available small)) a
    inside).trans (keep a inside)

/-- The data of the checker and of the witness are in the caller's memory. -/
theorem witnessedData (limits : WitnessLimits items) :
    Installed (witnessedBy table body i coin items) (dataParts table body i coin items) := by
  intro s mem j lt
  have := dataPlace limits s mem
  refine (thrown_kept (.inr ?_)).trans (Segment.installedWith (dataOrdered limits) mem j lt)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- So is the transaction. -/
theorem witnessedTx (limits : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin)
      (witnessedBy table body i coin items) := by
  intro a inside
  unfold Core.Legacy.region at inside
  refine (thrown_kept (by omega)).trans (Segment.outsideWith fun s mem => ?_)
  have := dataPlace limits s mem
  rw [BitVec.toNat_sub]
  omega

/-- All data are there after the loader has run. -/
theorem dataInstalled (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Installed (memory (witnessed body i coin items) empty sig pk)
      (dataParts methods body i coin items) :=
  suppliedData small (witnessedData limits) fun s mem => by
    have := dataPlace limits s mem
    omega

/-- The transaction is there too. -/
theorem witnessedKeeps (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin)
      (memory (witnessed body i coin items) empty sig pk) :=
  suppliedKeeps small (witnessedTx limits)

/-- The functions for witness programs. -/
theorem witnessCode (small : pk.length ≤ 10000) :
    CoreWitness.Linked permissions (memory m empty sig pk) := fun k => by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, executable ?_ ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> simp [codes]
  · cases k <;> decide +kernel

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

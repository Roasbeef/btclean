import BtcLean.Impl.ISA.Core.WitnessLoader
import BtcLean.Impl.ISA.X86.ThrowLoaded
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # One concrete memory with a witness on x86-64

  The loader of the P2SH proofs has a checker without prepared hashes and a
  witness of which only the emptiness is known. This module puts the checker,
  the prepared hashes and the items of the shared witness loader at free
  addresses. It also adds the functions for witness programs and the parts of
  an exception for a number that is too long.

  Checked claims:
  * The loader and its helper parts leave these addresses free.
  * Each of these parts is there, for every transaction and every witness
    within the size limits.
  * The transaction stays as it is.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.Legacy (Installed)
open BtcLean.Impl.ISA.Core.WitnessLoader (WitnessLimits dataOrdered dataParts dataPlace)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open Verify.SequencePool (permissions parts)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {body : TxBody} {i j : Nat}
  {coin : Coin} {items : List (List UInt8)} {x : Word}

/-- The six functions in the order of their addresses. -/
def codeParts : List Segment :=
  [.image Witness.Code.release.base Witness.Code.release.image,
    .image Witness.Code.insert.base Witness.Code.insert.image,
    .image Witness.Code.script.base Witness.Code.script.image,
    .image Witness.Code.program.base Witness.Code.program.image,
    .image Witness.Code.resize.base Witness.Code.resize.image,
    .image Witness.Code.anchor.base Witness.Code.anchor.image]

/-- The caller's memory with the transaction, the witness, the six functions
and the parts of an exception. The method table of the checker is at
`table`. -/
def witnessedBy (table : Word) (body : TxBody) (i : Nat) (coin : Coin)
    (items : List (List UInt8)) : Memory :=
  thrown (Segment.loadWith (Segment.loadWith (Core.Legacy.image body i coin) codeParts)
    (dataParts table body i coin items))

/-- The same with the checker of the generic class. -/
def witnessed (body : TxBody) (i : Nat) (coin : Coin) (items : List (List UInt8)) : Memory :=
  witnessedBy coreAMD64TransactionCheckerSlot body i coin items

/-- The functions do not overlap. -/
private theorem codeOrdered : Segment.ordered 0 codeParts = true := by decide +kernel

/-- The addresses of the six functions and of the data. -/
def freeRanges : List (Nat × Nat) :=
  (0x3600000, 0x50000000) :: codeParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

/-- The parts of an exception lie elsewhere. -/
private theorem codesApart : ∀ s ∈ throwParts, ∀ c ∈ codeParts,
    s.start.toNat + s.size ≤ c.start.toNat ∨
      (c.start.toNat + c.size ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 63) := by
  decide +kernel

/-- They are free. -/
private theorem isFree : Free freeRanges := by decide +kernel

/-- The loader keeps the caller's bytes in the free ranges. -/
theorem free (small : pk.length ≤ 10000) {r : Nat × Nat} (mem : r ∈ freeRanges)
    (low : r.1 ≤ x.toNat) (high : x.toNat < r.2) :
    memory (carried m) empty sig pk x = m x := free_of isFree small mem low high

/-- The address of a byte in a segment. -/
private theorem byteAt {s : Segment} (fit : s.start.toNat + s.size ≤ 2 ^ 63) (lt : j < s.size) :
    (s.start + word j).toNat = s.start.toNat + j := by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- All data are there after the loader has run. -/
theorem dataInstalled (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Installed (memory (carried (witnessed body i coin items)) empty sig pk)
      (dataParts coreAMD64TransactionCheckerSlot body i coin items) := by
  intro s mem j lt
  have place := dataPlace limits s mem
  have at_ := byteAt (by omega) lt
  exact ((free small (r := (0x3600000, 0x50000000)) List.mem_cons_self (by omega)
    (by omega)).trans (thrown_kept (.inr (by omega)))).trans
      (Segment.installedWith (dataOrdered limits) mem j lt)

/-- So are the functions for witness programs. -/
theorem witnessCode (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Witness.Linked permissions
      (memory (carried (witnessed body i coin items)) empty sig pk) := fun k => by
  have listed : Segment.image k.base k.image ∈ codeParts := by
    cases k <;> simp [codeParts]
  refine ⟨fun j lt => ?_, ?_⟩
  · have low : ∀ s ∈ codeParts, s.start.toNat + s.size ≤ 0x3600000 := by decide +kernel
    have high := low _ listed
    have at_ := byteAt (by omega) (s := Segment.image k.base k.image) lt
    refine (free small (List.mem_cons_of_mem _ (List.mem_map_of_mem listed)) ?_ ?_).trans
      ((Segment.outsideWith fun s mem => ?_).trans ((Segment.outsideWith fun s mem => ?_).trans
        (Segment.installedWith codeOrdered listed j lt)))
    · exact (Nat.le_add_right _ _).trans at_.ge
    · exact at_.trans_lt (Nat.add_lt_add_left lt _)
    · have place := codesApart s mem _ listed
      change _ ≤ (k.base + word j - s.start).toNat
      change (k.base + word j).toNat = k.base.toNat + j at at_
      change s.start.toNat + s.size ≤ k.base.toNat ∨ (k.base.toNat + k.image.size ≤
        s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 63) at place
      change j < k.image.size at lt
      rw [BitVec.toNat_sub, at_]
      omega
    · have place := dataPlace limits s mem
      change _ ≤ (k.base + word j - s.start).toNat
      change (k.base + word j).toNat = k.base.toNat + j at at_
      change k.base.toNat + k.image.size ≤ _ at high
      rw [BitVec.toNat_sub, at_]
      omega
  · cases k <;> exact Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)

/-- The parts lie outside the transaction. -/
theorem witnessedKeeps (limits : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image body i coin)
      (carried (witnessed body i coin items)) := by
  intro a inside
  refine (carriedKeeps a inside).trans ((thrown_kept ?_).trans
    ((Segment.outsideWith fun s mem => ?_).trans (Segment.outsideWith fun s mem => ?_)))
  · unfold Core.Legacy.region at inside
    omega
  all_goals
    unfold Core.Legacy.region at inside
    rw [BitVec.toNat_sub]
  · have := dataPlace limits s mem
    omega
  · have place : ∀ s ∈ codeParts, 0x5000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x2400000 := by
      decide +kernel
    have := place s mem
    omega

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded

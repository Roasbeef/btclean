import BtcLean.Impl.ISA.RV64.CoreTaprootAnnex
import BtcLean.Impl.ISA.RV64.CoreTaprootKeyPath
import BtcLean.Impl.ISA.Spend.TaprootRule

/-!
  # The verdict of VerifyWitnessProgram for Taproot on RV64

  Checked claims:
  * Without the TAPROOT flag the function accepts every witness.
  * With the flag, a witness that has at most one item besides the annex gets
    the reference verdict. One item is a signature for the output key.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (taproot_eq taprootBit oneBesides annexed_eq)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Eval.Consensus (argument)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext SpendError verifyWitnessProgramBy)
open BtcLean.Script.Taproot (stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open CoreSpend hiding Linked
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell checker vec src : Word} {P : SchnorrPlaces} {rows : List StackRow}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {flags : Script.Flags} {program : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- For the program `program` of version 1 outside P2SH VerifyWitnessProgram
has the result `verdict` and makes at most `need` requests. -/
def Runs (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell : Word) (program : List UInt8) (flags checker vec : Word) (need : Nat)
    (verdict : Except SpendError Unit) : Prop :=
  ∀ {C : ProgramCall} {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    C.cell = cell → C.hash = program → C.flags = flags → C.checker = checker →
    ProgramSetting p H lib S base u.mem C →
    Entry p H S base C vec mine (k + need) u →
    (∀ v, ProgramDone p H S base u.mem C mine k (spendValue verdict) (spendStatus verdict) v →
      Served p lib post v) → Served p lib post u

/-- The places of one Schnorr check inside the call `C`. -/
def callPlaces (P : SchnorrPlaces) (C : ProgramCall) (row : StackRow) : SchnorrPlaces :=
  { P with
    this := C.checker
    sig := row.ptr
    len := word row.bytes.length
    key := C.data
    exec := C.sp + 552#64
    err := C.err }

/-- The objects of the spend do not depend on the call. -/
theorem Spending.places {C : ProgramCall} {row : StackRow}
    (h : Spending p H lib S base P ctx input out) (same : C.checker = P.this) :
    Spending p H lib S base (callPlaces P C row) ctx input out := by
  have at_ : (callPlaces P C row).this = P.this := same
  exact { h with
    checker := at_ ▸ h.checker
    kind := at_ ▸ h.kind
    checkerEven := at_ ▸ h.checkerEven
    first := at_ ▸ h.first
    body := at_ ▸ h.body
    index := at_ ▸ h.index
    data := at_ ▸ h.data }

/-- Without the TAPROOT flag every witness is valid. -/
theorem runs_withoutFlag (sha : lib.Covers (CoreSha.library p))
    (input : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (off : flags.taproot = false) :
    Runs p H lib S base cell program (argument flags) checker vec 0
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post _ hash flags' _ setting entry next
  subst hash
  rw [taproot_eq size, off] at next
  exact withoutFlag setting sha input entry size (by rw [flags', taprootBit, off]; rfl) next

/-- The branch at the TAPROOT flag leads to the Taproot rules. -/
private theorem active (on : flags.taproot = true) :
    (if argument flags &&& 131072#64 = 0 then (402 : Word) else 870) = 870 := by
  rw [taprootBit, on]
  decide

/-- An empty witness is an error under the TAPROOT flag and valid without it.
The call does not read the prepared hashes. -/
theorem runs_empty (sha : lib.Covers (CoreSha.library p))
    (input : WitnessInput p H S base vec src []) (size : program.length = 32) :
    Runs p H lib S base cell program (argument flags) checker vec 0
      (verifyWitnessProgramBy flags ctx [] 1 program false) := by
  cases on : flags.taproot with
  | false => exact runs_withoutFlag sha input size on
  | true =>
    intro C mine k u post _ hash flags' _ setting entry next
    subst hash
    rw [taproot_eq size, on] at next
    refine begin setting sha input entry size fun v site h => ?_
    rw [flags', active on] at site
    exact emptyWitness setting site h next

/-- P2TR, key path. With the TAPROOT flag VerifyWitnessProgram has the verdict
of the reference rule for every witness with at most one item besides the
annex. -/
theorem runs_keySpend (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (spend : Spending p H lib S base P ctx input out) (items : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (key : (stripAnnex (rows.map StackRow.bytes)).length ≤ 1) :
    Runs p H lib S base cell program (argument flags) P.this vec 0
      (verifyWitnessProgramBy flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post _ hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting sha items entry size fun v site h => ?_
  rw [flags', active on] at site
  have rowsAt := items.items
  rcases rows with _ | ⟨row, _ | ⟨last, rest⟩⟩
  · exact emptyWitness setting site h next
  · exact oneSignature sha cover rep setting (spend.places checker) ⟨rfl, rfl, rfl, rfl⟩ size
      rowsAt rfl rfl site h next
  · obtain ⟨rfl, is⟩ := oneBesides key
    refine splitAnnex (n := 0) setting sha rowsAt rfl site h fun v other at_ marked => ?_
    obtain rfl : last = other := Option.some.inj at_
    simp only [is, ↓reduceIte] at marked
    obtain ⟨site, checked, present, digest, h⟩ := marked
    rw [ite_eq_left rfl] at site
    refine keyCheck sha cover rep setting (spend.places checker) ⟨rfl, rfl, rfl, rfl⟩ size rowsAt
      rfl rfl site (h.forget fun v mem => ?_) checked present digest ?_
    · simp only [markedCells, keyCells, List.mem_cons, List.cons_append, List.nil_append]
        at mem ⊢
      tauto
    · rwa [annexed_eq is] at next

end BtcLean.Impl.ISA.RV64.CoreTaproot

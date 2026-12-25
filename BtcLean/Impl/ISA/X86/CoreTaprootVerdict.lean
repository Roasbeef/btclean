import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.CoreTaprootAccept
import BtcLean.Impl.ISA.X86.CoreTaprootAnnex
import BtcLean.Impl.ISA.X86.CoreTaprootKeyPath
import BtcLean.Impl.ISA.X86.EvalConsensusMask

/-!
  # The verdict of VerifyWitnessProgram for Taproot on x86-64

  Checked claims:
  * Without the TAPROOT flag the function accepts every witness.
  * With the flag, a witness that has at most one item besides the annex gets
    the reference verdict. One item is a signature for the output key.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendContext SpendError verifyTaproot verifyWitnessProgram)
open BtcLean.Script.Taproot (annex? annexTag stripAnnex)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open Witness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs flagsArg checker vec src : Word} {P : SchnorrPlaces} {rows : List StackRow}
  {ctx : SpendContext} {input : TxIn} {out : TxOut} {flags : Script.Flags} {program : List UInt8}
  {need : Nat} {verdict : Except SpendError Unit}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- For the program `program` of version 1 outside P2SH VerifyWitnessProgram
has the result `verdict` and makes at most `need` requests. -/
def Runs (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) (program : List UInt8) (flags checker vec : Word) (need : Nat)
    (verdict : Except SpendError Unit) : Prop :=
  ∀ {C : ProgramCall} {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    C.hash = program → C.flags = flags → C.checker = checker →
    ProgramSetting p H lib S base u.mem fs C →
    Entry p H S base fs C vec mine (k + need) u →
    (∀ v, ProgramDone p H S base u.mem fs C mine k (spendValue verdict) (spendStatus verdict) v →
      Served p lib post v) → Served p lib post u

/-- The places of one Schnorr check inside the call `C`. -/
def callPlaces (P : SchnorrPlaces) (C : ProgramCall) (row : StackRow) : SchnorrPlaces :=
  { P with
    this := C.checker
    sig := row.ptr
    len := word row.bytes.length
    key := C.data
    exec := C.sp + 528#64
    err := C.err }

/-- The objects of the spend do not depend on the call. -/
theorem Spending.places {C : ProgramCall} {row : StackRow}
    (h : Spending p H S base P ctx input out) (same : C.checker = P.this) :
    Spending p H S base (callPlaces P C row) ctx input out := by
  have at_ : (callPlaces P C row).this = P.this := same
  exact { h with
    checker := at_ ▸ h.checker
    checkerEven := at_ ▸ h.checkerEven
    first := at_ ▸ h.first
    body := at_ ▸ h.body
    index := at_ ▸ h.index
    data := at_ ▸ h.data }

/-- Version 1 follows the Taproot rules when the flag is on. -/
theorem taproot_eq {witness : List (List UInt8)} (size : program.length = 32) :
    verifyWitnessProgram flags ctx witness 1 program false =
      if flags.taproot then verifyTaproot flags ctx witness program else .ok () := by
  rw [verifyWitnessProgram, ite_eq_right (by decide), ite_eq_left ⟨rfl, size, rfl⟩]

/-- The flag word has the TAPROOT bit exactly when the flag is on. -/
theorem taprootBit : Eval.Consensus.argument flags &&& 131072#64 =
    if flags.taproot then 131072#64 else 0#64 := by
  have mask := (Spend.coreFlagWord_masks flags).2.2.2.2.2.2.1
  rw [Eval.Consensus.argument]
  generalize Spend.coreFlagWord flags = w at *
  generalize flags.taproot = on at *
  cases on <;> simp only [Bool.false_eq_true, ↓reduceIte] at mask ⊢ <;> bv_decide

/-- Without the TAPROOT flag every witness is valid. -/
theorem runs_withoutFlag (input : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (off : flags.taproot = false) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) checker vec 0
      (verifyWitnessProgram flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, off] at next
  exact withoutFlag setting input entry size (by rw [flags', taprootBit, off]; rfl) next

/-- With at least two items and at most one besides the annex, there are two
items and the second one is the annex. -/
theorem oneBesides {row last : StackRow} {rest : List StackRow}
    (key : (stripAnnex ((row :: last :: rest).map StackRow.bytes)).length ≤ 1) :
    rest = [] ∧ last.bytes.head? = some 0x50 := by
  unfold stripAnnex at key
  split at key
  · rename_i has
    obtain ⟨a, is⟩ := Option.isSome_iff_exists.mp has
    simp only [List.length_dropLast, List.length_map, List.length_cons] at key
    obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨-, same, first⟩ := (Script.Taproot.annex?_eq_some_iff _ _).mp is
    simp only [List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at same
    exact ⟨rfl, same ▸ first⟩
  · simp only [List.length_map, List.length_cons] at key
    omega

/-- The rule for one item and an annex. -/
theorem annexed_eq {row last : StackRow} (is : last.bytes.head? = some 0x50) :
    verifyTaproot flags ctx ([row, last].map StackRow.bytes) program =
      ctx.checkSchnorrSignature (some last.bytes) none row.bytes program := by
  have has : annex? ([row, last].map StackRow.bytes) = some last.bytes :=
    (Script.Taproot.annex?_eq_some_iff _ _).mpr ⟨by simp, by simp, is⟩
  simp only [verifyTaproot, stripAnnex, has, Option.isSome_some, ↓reduceIte]
  rfl

/-- P2TR, key path. With the TAPROOT flag VerifyWitnessProgram has the verdict
of the reference rule for every witness with at most one item besides the
annex. -/
theorem runs_keySpend (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (spend : Spending p H S base P ctx input out) (items : WitnessInput p H S base vec src rows)
    (size : program.length = 32) (on : flags.taproot = true)
    (key : (stripAnnex (rows.map StackRow.bytes)).length ≤ 1) :
    Runs p H lib S base fs program (Eval.Consensus.argument flags) P.this vec 0
      (verifyWitnessProgram flags ctx (rows.map StackRow.bytes) 1 program false) := by
  intro C mine k u post hash flags' checker setting entry next
  subst hash
  rw [taproot_eq size, on] at next
  refine begin setting items entry size fun v site kind h => ?_
  rw [ite_eq_right (by rw [flags', taprootBit, on]; decide)] at site
  have rowsAt := items.items
  rcases rows with _ | ⟨row, _ | ⟨last, rest⟩⟩
  · exact emptyWitness setting site kind h next
  · exact oneSignature sha cover rep setting (spend.places checker) ⟨rfl, rfl, rfl, rfl⟩ size
      rowsAt rfl rfl site kind h next
  · obtain ⟨rfl, is⟩ := oneBesides key
    refine splitAnnex (n := 0) setting sha rowsAt rfl site kind h fun v other at_ marked => ?_
    obtain rfl : last = other := Option.some.inj at_
    simp only [is, ↓reduceIte] at marked
    obtain ⟨⟨site, status, itemsAt, -⟩, checked, present, digest, h⟩ := marked
    rw [ite_eq_left rfl] at site
    refine keyCheck sha cover rep setting (spend.places checker) ⟨rfl, rfl, rfl, rfl⟩ size rowsAt
      rfl rfl site status itemsAt (h.forget fun v mem => ?_) checked present digest ?_
    · simp only [markCells, checkCells, ProgramCall.building, List.mem_cons] at mem ⊢
      tauto
    · rwa [annexed_eq is] at next

end BtcLean.Impl.ISA.X86.CoreTaproot

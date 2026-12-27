import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Clean
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Enter
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Nested

/-!
# Core's witness signature operations of an input on RV64

`CountWitnessSigOps` gives the signature operations that Core counts for the
witness of an input. The witness program is the script of the spent output, or the
last push of the input when that output is a script hash.

Checked claims:

* `leads_countWitnessSigOps`: the machine code returns the low half of the count
  of the Lean rule `countWitnessSigOps`. It returns every block that it gets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r : Nat → Word}
  {cell s : Word} {sig lock : List UInt8} {witness : List (List UInt8)} {flags : Flags}
  {m : Memory}

/-- The count for the last push of a script hash input. -/
theorem inputHidden (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (pushes : isPushOnly sig = true)
    {t : State} (now : InputPushes p lib H cell r m t) :
    Leads p lib t fun t => ∃ spent, spent ≤ inputCost lock sig witness ∧
      InputCounted p lib H cell r m (((pushOnlyLastData sig []).bind witnessProgram?).elim 0
        fun x => witnessSigOps x.1 x.2 witness) spent t := by
  have stack := site.stack
  have taken := site.taken
  obtain ⟨b, text, place⟩ := site.sigAt.place
  refine (inputEnter site text place rfl now).bind fun t now => ?_
  refine (inputSigOpsLoop cover site pushes place rfl now).bind fun t now => ?_
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u11, regs, saved, empty, data, ptr, b, c, walk⟩ := now
  dsimp only at at_ u11 regs saved empty walk
  rw [ite_eq_left rfl] at at_
  subst at_
  have last : pushOnlyLastData sig [] = some data := by rw [walk.count, pushOnlyLastData]
  have short : data.length ≤ sig.length := by simpa using walk.length
  have limit : data.length < 2 ^ 30 := (short.trans site.sigSmall).trans_lt (by decide)
  rw [last]
  refine (inputPlace cover site regs saved empty walk.held (Nat.sub_le ..) short).bind ?_
  rintro ⟨pc, q, out⟩ ⟨at_, d, placed, q15, q19, q20, q23, q22⟩
  dsimp only at at_ placed q15 q19 q20 q23 q22
  subst at_
  refine (inputCopy site short placed q15 q19 q20 q23 q22).bind ?_
  rintro ⟨pc, q, out⟩ ⟨at_, placed, script⟩
  dsimp only at at_ placed script
  subst at_
  refine (inputNested cover site (by simp only [List.length_nil]; omega) short placed script).bind
    ?_
  rintro ⟨pc, q, out⟩ (⟨no, at_, held⟩ | ⟨v, program, b', c', yes, at_, q10, held⟩)
  · dsimp only at at_ held
    subst at_
    refine (inputDropped cover stack limit held).bind ?_
    rintro ⟨pc, q, out⟩ ⟨at_, two⟩
    dsimp only at at_ two
    subst at_
    rw [show (some data).bind witnessProgram? = none from no]
    refine (inputZero cover stack taken two).mono fun _ done => ⟨_, ?_, done⟩
    unfold inputCost
    simp only [List.length_nil]
    omega
  · dsimp only at at_ q10 held
    subst at_
    refine (inputScript cover stack limit q10 held).bind ?_
    rintro ⟨pc, q, out⟩ ⟨at_, q8, two⟩
    dsimp only at at_ q8 two
    subst at_
    rw [show (some data).bind witnessProgram? = some (v, program) from yes]
    refine (inputData cover stack taken q8 two).mono fun _ done => ⟨_, ?_, done⟩
    unfold inputCost
    omega

/-- `CountWitnessSigOps` returns the low half of the count of the Lean rule. -/
theorem leads_countWitnessSigOps (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (callees : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : InputSite p lib H r flags sig lock s witness m) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase, r, m⟩
      (InputBack H r (countWitnessSigOps flags sig lock witness) (inputCost lock sig witness) m) :=
      by
  have link := site.link
  have stack := site.stack
  have taken := site.taken
  have finish {t : State} {n spent : Nat} (few : spent ≤ inputCost lock sig witness)
      (eq : countWitnessSigOps flags sig lock witness = n)
      (now : InputCounted p lib H cell r m n spent t) : Leads p lib t (InputBack H r
        (countWitnessSigOps flags sig lock witness) (inputCost lock sig witness) m) := by
    rw [eq]
    exact inputFree cover link stack taken now few
  refine (inputStart host code callees site).bind ?_
  rintro t (⟨back, keeps, since, value⟩ | ⟨on, now⟩)
  · exact .done ⟨back, keeps, since.less (Nat.zero_le _), value⟩
  refine (inputDirect cover site now).bind ?_
  rintro t (⟨v, program, found, now⟩ | ⟨plain, now⟩)
  · refine finish (by unfold inputCost; omega) ?_ now
    simp only [countWitnessSigOps, on, found, Bool.not_true, Bool.false_eq_true, ite_false]
  refine (inputHash site now).bind ?_
  rintro t (⟨no, now⟩ | ⟨hash, pushes, now⟩)
  · refine finish (Nat.zero_le _) ?_ now
    simp only [countWitnessSigOps, on, plain, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · rename_i hash
      have := isPushOnly_eq_isSome sig []
      split
      · rename_i found
        rw [found] at this
        exact absurd ⟨hash, this⟩ no
      · rfl
    · rfl
  · refine (inputHidden cover site pushes now).bind ?_
    rintro t ⟨spent, few, now⟩
    refine finish few ?_ now
    simp only [countWitnessSigOps, on, plain, hash, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true]
    cases pushOnlyLastData sig [] with
    | none => rfl
    | some data => cases found : witnessProgram? data <;> simp [found]

end BtcLean.Impl.ISA.RV64.Chain

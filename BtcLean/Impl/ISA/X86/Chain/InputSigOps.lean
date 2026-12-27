import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Clean
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Enter
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Nested
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Round

/-!
# Core's witness signature operations of an input on x86-64

`CountWitnessSigOps` gives the signature operations that Core counts for the
witness of an input. The witness program is the script of the spent output, or the
last push of the input when that output is a script hash.

Checked claims:

* `leads_countWitnessSigOps`: the machine code returns the low half of the count
  of the Lean rule `countWitnessSigOps`. It returns every block that it gets.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (inputCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (countWitnessSigOps isPushOnly isPushOnly_eq_isSome pushOnlyLastData
  witnessProgram? witnessSigOps)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r : Nat → Word} {f : Flags} {sig lock : List UInt8} {witness : List (List UInt8)}
  {flags : Script.Flags} {m : Memory}

/-- The count for the last push of a script hash input. -/
theorem inputHidden (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) (pushes : isPushOnly sig = true)
    {t : State} (now : InputPushes p H fs r m t) :
    Leads p lib t fun t => ∃ spent, spent ≤ inputCost lock sig witness ∧
      InputCounted p H fs r m (((pushOnlyLastData sig []).bind witnessProgram?).elim 0
        fun x => witnessSigOps x.1 x.2 witness) spent t := by
  obtain ⟨b, text, place⟩ := site.sigAt.place
  refine from_there (inputEnter host site text place now) ?_
  rintro u g heap ⟨walk, u0, u6⟩
  refine inputLoop host cover site pushes place walk u0 u6 ?_
  rintro u g heap ⟨regs, -, -, saved, empty, data, ptr, b, c, walk⟩
  have last : pushOnlyLastData sig [] = some data := by rw [walk.count, pushOnlyLastData]
  have short : data.length ≤ sig.length := by simpa using walk.length
  have limit : data.length < 2 ^ 30 := (short.trans site.sigSmall).trans_lt (by decide)
  rw [last]
  refine from_there (inputPlace host cover site regs saved empty (Nat.sub_le ..) short walk.held) ?_
  rintro u g heap ⟨d, placed, u0, u12, u15, u2⟩
  refine from_there (inputCopy host site short placed u0 u12 u15 u2) ?_
  rintro u g heap ⟨placed, script⟩
  refine (inputNested host cover site (by simp only [List.length_nil]; omega) short placed
    script).bind ?_
  rintro ⟨pc, u, g, heap, seg⟩ (⟨no, at_, tls, u4, df, held⟩ |
    ⟨v, program, b', c', yes, at_, tls, u4, df, u0, held⟩)
  · dsimp only at at_ tls u4 df held
    subst at_
    obtain rfl := tls.symm
    refine from_there (inputDropped host cover site limit held u4 df) ?_
    rintro u g heap ⟨u4, df, two⟩
    rw [show (some data).bind witnessProgram? = none from no]
    refine (inputZero host cover site two u4 df).mono fun _ done => ⟨_, ?_, done⟩
    unfold inputCost
    simp only [List.length_nil]
    omega
  · dsimp only at at_ tls u4 df u0 held
    subst at_
    obtain rfl := tls.symm
    refine from_there (inputScript host cover site limit held u4 df) ?_
    rintro w g heap ⟨w4, df, w3, two⟩
    rw [show (some data).bind witnessProgram? = some (v, program) from yes]
    refine (inputData host cover site two w4 df (w3.trans u0)).mono fun _ done => ⟨_, ?_, done⟩
    unfold inputCost
    omega

/-- `CountWitnessSigOps` returns the low half of the count of the Lean rule. -/
theorem leads_countWitnessSigOps (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock s witness m) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase, r, f, m, fs⟩ (InputBack H r f fs
      (countWitnessSigOps flags sig lock witness) (inputCost lock sig witness) m) := by
  have finish {t : State} {n spent : Nat} (few : spent ≤ inputCost lock sig witness)
      (eq : countWitnessSigOps flags sig lock witness = n)
      (now : InputCounted p H fs r m n spent t) : Leads p lib t (InputBack H r f fs
        (countWitnessSigOps flags sig lock witness) (inputCost lock sig witness) m) := by
    rw [eq]
    exact inputFree host cover site few now
  refine (inputStart host code callees site).bind ?_
  rintro t (⟨back, keeps, since, value⟩ | ⟨on, now⟩)
  · exact .done ⟨back, keeps, since.less (Nat.zero_le _), value⟩
  refine (inputDirect host cover site now).bind ?_
  rintro t (⟨v, program, found, now⟩ | ⟨plain, now⟩)
  · refine finish (by unfold inputCost; omega) ?_ now
    simp only [countWitnessSigOps, on, found, Bool.not_true, Bool.false_eq_true, ite_false]
  refine (inputHash host site now).bind ?_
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
  · refine (inputHidden host cover site pushes now).bind ?_
    rintro t ⟨spent, few, now⟩
    refine finish few ?_ now
    simp only [countWitnessSigOps, on, plain, hash, Bool.not_true, Bool.false_eq_true, ite_false,
      ite_true]
    cases pushOnlyLastData sig [] with
    | none => rfl
    | some data => cases found : witnessProgram? data <;> simp [found]

end BtcLean.Impl.ISA.X86.Chain

import BtcLean.Impl.ISA.RV64.CheckSigTapscript
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.MultisigTapscript
import BtcLean.Impl.ISA.RV64.OpcodeRuns
import BtcLean.Impl.ISA.RV64.SigAddTapscript
import BtcLean.Impl.ISA.RV64.SignatureRuns

/-!
  # The signature opcodes of a tapscript on RV64

  This module puts the proofs of the opcodes for one tapscript together. The
  signature opcodes follow BIP342. All other opcodes are the same as for older
  scripts.

  Checked claims:
  * In a tapscript OP_CHECKSIG, OP_CHECKSIGVERIFY and OP_CHECKSIGADD do what the
    Script rule says.
  * OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY return an error, as the rule
    says.
  * The functions of all opcodes meet the contract of the script loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.CheckSigLoop (ByteCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig checkSig)

variable {j : Job} {lib : Library} {spend : SpendContext} {annex : Option (List UInt8)}
  {leaf : Hash256} {depth cost inner room e fee most : Nat} {op : UInt8}

/-- A larger budget and a larger stack do no harm. -/
theorem TapscriptNeeds.raise
    (M : TapscriptNeeds (j.plain inner) lib spend annex leaf room e fee most)
    (le : inner ≤ j.fee) : TapscriptNeeds j lib spend annex leaf room e fee most where
  version := M.version
  checker := M.checker
  texts := M.texts
  leaf := M.leaf
  calls := M.calls
  cache := M.cache
  null := M.null
  cached := M.cached
  deep := by
    have deep := M.deep
    change _ ∧ _ ∧ 1056 + room ≤ j.need - 48 at deep
    omega
  empty := ⟨M.empty.1.trans le, M.empty.2.trans le⟩
  price := fun ext =>
    ⟨(M.price ext).1.trans (Nat.add_le_add_right le _),
      (M.price ext).2.trans (Nat.add_le_add_right le _)⟩

/-- The code for the push of the answer. -/
theorem OpcodeNeeds.bytes (N : OpcodeNeeds j lib spend depth cost inner)
    (M : TapscriptNeeds j lib spend annex leaf room e fee most) (v : Visit)
    (m : Btcd.RiscV.Memory) (extra : j.extra v.I m) : ByteCode (ground j v m) lib e where
  text := (M.texts _ _ extra).1
  jump := (N.at_ extra).texts _ (by in_image)
  make := (N.at_ extra).texts _ (by in_image)
  type := (N.at_ extra).types (btcdRV64TrueTypeBase, btcdRV64TrueType) (by in_image)
  barrier := (N.at_ extra).barrier
  makes := (M.calls _ _ extra).build.verify.hash.makes

/-- Every opcode of a tapscript has its proof. -/
theorem OpcodeNeeds.tapscript (N : OpcodeNeeds j lib spend depth cost inner)
    (M : TapscriptNeeds (j.plain inner) lib spend annex leaf room e fee most) :
    Obligations j lib := by
  have deep := N.deep
  have number := N.fees.number
  have one : j.H.charge 24 ≤ inner := by omega
  have K := M.raise N.le
  have box : ∀ (v : Visit) m, j.extra v.I m → BoxCode (ground j v m) lib :=
    fun v m extra => (N.at_ extra).box N.calls
  have nip : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64NipNBase, btcdRV64NipN) :=
    fun I m extra => (N.image I m extra).texts _ (by in_image)
  have single := CheckSigLoop.checkSig_leaf (op := 172) K (N.bytes K) nip box
  have several := multisig_disabled (op := 174) (fun I m extra => (K.texts I m extra).2) box
    K.version (by omega) (one.trans N.le)
  have sigVerify := checkSigVerify_runs N.verifies
    (CheckSigLoop.checkSig_leaf (j := j.plain inner) M (N.bytes K) nip box)
  have multiVerify := checkMultiSigVerify_runs N.verifies
    (multisig_disabled (j := j.plain inner) (fun I m extra => (K.texts I m extra).2) box
      K.version (by change 600 ≤ j.need - 48; omega) one)
  rw [Job.plain_under (by omega)] at sigVerify multiVerify
  have sigAdd := SigAdd.checkSigAdd_leaf (op := 186) K
    (fun I m extra => (N.image I m extra).texts _ (by in_image))
    (fun _ _ extra => (N.at_ extra).popNumber N.calls N.write)
    fun _ _ extra => (N.at_ extra).push N.calls
  exact N.obligations_with
    (single.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl) sigVerify
    (several.runs (kind := .checkMultiSig false) (by decide) rfl fun _ _ _ => rfl) multiVerify
    (sigAdd.runs (kind := .checkSigAdd) (by decide) rfl fun _ _ _ => rfl)

end BtcLean.Impl.ISA.RV64.Loop

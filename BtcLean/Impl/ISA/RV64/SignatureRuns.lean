import BtcLean.Impl.ISA.RV64.CheckSigFollows
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.MultisigFollows
import BtcLean.Impl.ISA.RV64.OpcodeRuns
import BtcLean.Impl.ISA.RV64.ProgramNeeds
import BtcLean.Impl.ISA.RV64.SignatureNeeds

/-!
  # The four signature opcodes on RV64

  Checked claims:
  * OP_CHECKSIG, OP_CHECKMULTISIG and their VERIFY forms do what the Script rule
    says, for every legacy script and every version-zero witness script of at most
    10000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig checkSig)

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext}
  {index depth cost inner e sum : Nat} {op : UInt8}

/-- A larger budget and a larger stack do no harm. -/
theorem SignatureNeeds.raise (N : SignatureNeeds (j.plain inner) lib S V E spend index e sum)
    (le : inner ≤ j.fee) : SignatureNeeds j lib S V E spend index e sum := by
  have deep := N.deep
  change 1480 + S.depth + V.depth ≤ j.need - 48 ∧ 1056 + E.depth ≤ j.need - 48 ∧
    1176 + e ≤ j.need - 48 at deep
  exact {
    checker := N.checker
    known := N.known
    deep := by omega
    hash := N.hash
    calls := N.calls
    covers := N.covers
    single := fun I m a c code sig one two three four =>
      (N.single I m a c code sig one two three four).trans le
    operands := fun n k one two => (N.operands n k one two).trans le
    several := fun I m c code one two three four five six =>
      (N.several I m c code one two three four five six).trans le }

/-- A larger budget does no harm to a witness script. -/
theorem ProgramNeeds.raise (W : ProgramNeeds (j.plain inner) lib V E spend e sum)
    (le : inner ≤ j.fee) : ProgramNeeds j lib V E spend e sum :=
  ⟨W.segwit, W.serves, W.price.trans le⟩

/-- The premises for one script. -/
theorem SignatureNeeds.needs (N : SignatureNeeds j lib S V E spend index e sum)
    (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (W : j.ctx.sigVersion = .witnessV0 → ProgramNeeds j lib V E spend e sum)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    CheckNeeds j lib S V E spend index e sum where
  ecdsa := ecdsa
  checker := N.checker
  known := N.known
  list := list
  deep := N.deep
  hash := N.hash
  calls := N.calls
  covers := N.covers
  segwit := fun version => (W version).segwit
  serves := fun version => (W version).serves

/-- The code of OP_CHECKSIG follows its rule. -/
theorem SignatureNeeds.single_follows (N : SignatureNeeds j lib S V E spend index e sum)
    (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (W : j.ctx.sigVersion = .witnessV0 → ProgramNeeds j lib V E spend e sum)
    (small : j.ctx.script.length ≤ 10000)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (bare : ¬Bare op) (short : j.H.charge 24 ≤ j.fee) :
    Follows j lib btcdRV64OpcodeCheckSigBase op (checkSig j.ctx false) :=
  CheckSigLoop.checkSig_follows (N.needs ecdsa W list) bare
    (fun _ _ _ given name => not_keyHash (name ▸ given.running) bare) short
    (fun _ I m a c k sig one two three =>
      N.single I m a c _ sig one two (by rw [List.length_drop]; omega) three)
    fun version => (W version).price

/-- The code of OP_CHECKMULTISIG follows its rule. -/
theorem SignatureNeeds.several_follows (N : SignatureNeeds j lib S V E spend index e sum)
    (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (W : j.ctx.sigVersion = .witnessV0 → ProgramNeeds j lib V E spend e sum)
    (small : j.ctx.script.length ≤ 10000)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (bare : ¬Bare op) :
    Follows j lib btcdRV64OpCheckMultiSigBase op (checkMultiSig j.ctx false) :=
  Multisig.checkMultiSig_follows (N.needs ecdsa W list) bare
    (fun _ _ _ given name => not_keyHash (name ▸ given.running) bare) N.operands
    fun I m c k one two => N.several I m c _ one two (by rw [List.length_drop]; omega)

/-- The premises of the two VERIFY forms. -/
theorem OpcodeNeeds.verifies (N : OpcodeNeeds j lib spend depth cost inner) :
    CheckVerifies (j.plain inner) lib j.fee where
  checkSig := fun I m extra => (N.image I m extra).texts _ (by in_image)
  checkMultiSig := fun I m extra => (N.image I m extra).texts _ (by in_image)
  verify := fun v m extra => (N.at_ extra).verify N.calls N.write N.data
  deep := by
    have := N.deep
    change 232 ≤ j.need - 48
    omega
  price := N.fees.verify

/-- Every opcode of a legacy script or a version-zero witness script has its
proof. -/
theorem OpcodeNeeds.ecdsa (N : OpcodeNeeds j lib spend depth cost inner)
    (M : SignatureNeeds (j.plain inner) lib S V E spend index e sum)
    (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (W : j.ctx.sigVersion = .witnessV0 → ProgramNeeds (j.plain inner) lib V E spend e sum)
    (small : j.ctx.script.length ≤ 10000)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    Obligations j lib := by
  have deep := N.deep
  have number := N.fees.number
  have one : j.H.charge 24 ≤ inner := by omega
  have K := M.raise N.le
  have R := fun version => (W version).raise N.le
  have free (op : UInt8) (h : ¬(op.toNat ≤ 96 ∨ op = 0x87 ∨ op = 0xa9)) : ¬Bare op := h
  have single := K.single_follows (op := 172) ecdsa R small list (free _ (by decide))
    (one.trans N.le)
  have several := K.several_follows (op := 174) ecdsa R small list (free _ (by decide))
  have sigVerify := checkSigVerify_runs N.verifies
    (M.single_follows (op := 173) ecdsa W small list (free _ (by decide)) one)
  have multiVerify := checkMultiSigVerify_runs N.verifies
    (M.several_follows (op := 175) ecdsa W small list (free _ (by decide)))
  rw [Job.plain_under (by omega)] at sigVerify multiVerify
  exact N.obligations ecdsa
    (single.runs (kind := .checkSig false) (by decide) rfl fun _ _ _ => rfl) sigVerify
    (several.runs (kind := .checkMultiSig false) (by decide) rfl fun _ _ _ => rfl) multiVerify

/-- Every opcode of a legacy script has its proof. -/
theorem OpcodeNeeds.legacy (N : OpcodeNeeds j lib spend depth cost inner)
    (M : SignatureNeeds (j.plain inner) lib S V E spend index e sum)
    (base : j.ctx.sigVersion = .base) (small : j.ctx.script.length ≤ 10000)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    Obligations j lib :=
  N.ecdsa M (by rw [base]; decide) (fun version => by rw [base] at version; cases version) small
    list

end BtcLean.Impl.ISA.RV64.Loop

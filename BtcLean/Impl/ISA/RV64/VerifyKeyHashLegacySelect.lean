import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyStart

/-!
  # RV64 legacy signature hash selection

  The base version bypasses the witness path. Only SINGLE reads the
  output vector before selecting a digest. The mode stored at offset
  eight has its high bits cleared, while offset 48 retains all of them.

  Checked claims:
  * The branch mask is exactly the independent SINGLE predicate.
  * The constant path is taken precisely for a missing SINGLE output.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (transaction HeaderAt)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m : Memory} {body : TxBody} {i : Nat} {method : UInt8}

/-- The linked low-five-bit mask detects SINGLE even when other bits are set. -/
theorem hashSingle (method : UInt8) :
    (word method.toNat &&& 31) = 3 ↔ isSingle method.toUInt32 = true := by
  have wide : word method.toNat = method.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rfl
  rw [wide]
  simp only [isSingle, Script.Sighash.baseType, beq_iff_eq, ← UInt32.toBitVec_inj,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- The registers needed by the hash writer and the constant path retain
the arguments, link, platform state and input stride inverse. -/
def HashChosen (r q : Nat → Word) (i : Nat) : Prop :=
  q 2 = hashFrame ∧ q 8 = r 11 ∧ q 9 = word i ∧ q 19 = r 15 ∧
  q 21 = transaction ∧ q 27 = word i ∧ q 10 = r 10 ∧ q 16 = 0 ∧ q 17 = r 17 ∧
  q 1 = r 1 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 18 = 0x4ec4ec4ec4ec4ec5

/-- The hash routine saves the masked mode next to the original arguments. -/
def saveMode (m : Memory) (method : UInt8) : Memory :=
  store64 m (hashFrame + 8) (word method.toNat &&& 31)

/-- On a base-version call the linked output test reaches the constant
copy exactly for SINGLE with no output at the selected input number. -/
theorem hashSelect
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (start : HashStarted r q i) (version : r 16 = 0)
    (mode : readLE m (hashFrame + 48) 8 = word method.toNat)
    (view : HeaderAt m body) (limits : Spend.TxLimits body) (valid : i < body.inputs.val.length)
    (inverse : readLE m coreRV64InverseFiveBase 8 = 0xcccccccccccccccd) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 114, q, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase +
        (if isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i then 1278 else 166) ∧
      HashChosen r t.regs i ∧ t.mem = saveMode m method) := by
  obtain ⟨top, _, idx, tx, full, dest, code, _, amount, ver, cache, link, gp, tp, stride⟩ := start
  change readLE m (coreRV64SignatureHashBase + 2765510#64) 8 = _ at inverse
  rv_window mapped ex
  rw [ver, version, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as stored with [mode]
  by_cases single : isSingle method.toUInt32 = true
  · have test := (hashSingle method).mpr single
    rw [ite_eq_right (by simpa using test)]
    rv_window stored ex
    rw [tx]
    refine ⟨transactionRead (by decide), transactionRead (by decide), access (by decide), ?_⟩
    simp (disch := exact away (by decide)) only [DisjointRead.read_store, inverse]
    rw [hashOutputCount view limits, idx]
    have small := limits.inputs
    have bound := limits.outputs
    have iNat : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have oNat : (word body.outputs.val.length).toNat = body.outputs.val.length :=
      Nat.mod_eq_of_lt (by omega)
    by_cases missing : body.outputs.val.length ≤ i
    · rw [ite_eq_left (by simp [iNat, oNat]; omega)]
      exact ⟨_, .refl, by rw [ite_eq_left ⟨single, missing⟩]; rfl,
        ⟨top, code, idx, amount, tx, full, dest, ver.trans version, cache, link, gp, tp, stride⟩,
        rfl⟩
    rw [ite_eq_right (by simp [iNat, oNat]; omega)]
    exact ⟨_, .refl, by rw [ite_eq_right (fun h => missing h.2)]; rfl,
      ⟨top, code, idx, amount, tx, full, dest, ver.trans version, cache, link, gp, tp, stride⟩,
      rfl⟩
  have test := mt (hashSingle method).mp single
  rw [ite_eq_left (by simpa using test)]
  exact ⟨_, .refl, by rw [ite_eq_right (fun h => single h.1)]; rfl,
    ⟨top, code, idx, amount, tx, full, dest, ver.trans version, cache, link, gp, tp, stride⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

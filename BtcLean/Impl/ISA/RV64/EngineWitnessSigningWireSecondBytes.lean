import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondFrame

/-!
  # The RV64 driver receives double SHA-256 on its stack

  Checked claims:
  * The stored digest is determined by the actual argument to one-shot SHA.
  * All 32 bytes agree with the independently defined legacy digest.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

private theorem sliceBytes {len : Word} (actual : ShaReply.argument m ptr len = code) :
    ∀ i (hi : i < code.length), m (ptr + word i) = code[i].toBitVec := by
  subst code
  intro i hi
  simp [ShaReply.argument]

/-- Every byte of the actual caller's result is the corresponding
byte of double SHA-256 on the accumulated message. -/
theorem SecondGrant.byte (grant : SecondGrant baseMem scratch prior u v)
    (j : Nat) (hj : j < (Sha256.sha256d prior).length) :
    v.mem (driverSP + 8 + word j) = (Sha256.sha256d prior)[j].toBitVec := by
  have short : j < 32 := hj.trans_le (Sha256.sha256_length _).le
  have low : DisjointRead 0x7000 ((u.regs 2).toNat - 0x7000) (driverSP + 8) 32 := by
    rw [grant.call.caller.1]; exact separate (by decide) (by decide) (by decide)
  have high : DisjointRead (u.regs 2 + 40) 24 (driverSP + 8) 32 := by
    rw [grant.call.caller.1]; exact separate (by decide) (by decide) (by decide)
  rw [grant.mem, (streamPrivate_frame _ _ _).byte low short,
    (shaArgs_framed _).byte high short, shaOutput, grant.call.caller.1]
  exact ShaReply.digest (by rw [grant.call.slice.2.1, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) (sliceBytes grant.call.argument) j hj

/-- Reading the whole 32-byte stack result at the restored SP
gives the independent signing digest for the selected input. -/
theorem SecondGrant.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (grant : SecondGrant baseMem scratch (legacyPreimage code tx.body i tag) u v) :
    ShaReply.argument v.mem (v.regs 2 + 8) 32 = (legacy code tx i tag).val := by
  rw [grant.caller.1, legacy_eq_digest _ _ valid
    (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  change ShaReply.argument v.mem (driverSP + 8) 32 =
    Sha256.sha256d (legacyPreimage code tx.body i tag)
  exact ShaReply.reads (by rw [Sha256.sha256d, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256d, Sha256.sha256_length]; decide) grant.byte

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

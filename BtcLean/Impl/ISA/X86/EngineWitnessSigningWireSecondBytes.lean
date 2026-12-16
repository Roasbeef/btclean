import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondFrame

/-!
  # The x86-64 stack digest after one-shot SHA-256

  Checked claims:
  * Every result byte comes from double SHA-256 on the exact preimage.
  * The checked driver continuation reads the independent legacy digest.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

open BtcLean.Script.Sighash

private theorem argumentBytes {len : Word} (actual : ShaReply.argument m ptr len = code) :
    ∀ j (hj : j < code.length), m (ptr + word j) = code[j].toBitVec := by
  subst code
  intro j hj
  simp [ShaReply.argument]

/-- The computed digest occupies the 32 bytes immediately above the
pushed link. Neither the three spills nor arbitrary scratch can alter it. -/
theorem SecondGrant.byte (grant : SecondGrant p scratch prior u v)
    (j : Nat) (hj : j < (Sha256.sha256d prior).length) :
    v.mem (driverSP + 8 + word j) = (Sha256.sha256d prior)[j].toBitVec := by
  have gap : DisjointRead 0x7000 (shaScratch (u.regs 4)) (u.regs 4 + 8) 32 := by
    rw [grant.call.caller.1]
    exact separate (by decide) (by decide) (by decide)
  have short := hj.trans_le (Sha256.sha256_length _).le
  rw [grant.mem, ← grant.call.caller.1, shaEffect, (clobber_frame _ _ _).byte gap short]
  exact shaResult_digest _ _ (by rw [grant.call.slice.2.1, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) (argumentBytes grant.call.argument) j hj

/-- The driver's returned digest is the independent legacy hash of the
selected transaction and script, measured at the actual stack pointer. -/
theorem SecondGrant.digest {tag : UInt32} (valid : i < tx.body.inputs.val.length)
    (regular : ¬(isSingle tag ∧ tx.body.outputs.val.length ≤ i))
    (grant : SecondGrant p scratch (legacyPreimage code tx.body i tag) u v) :
    ShaReply.argument v.mem (v.regs 4) 32 = (legacy code tx i tag).val := by
  rw [grant.caller.1, legacy_eq_digest _ _ valid
    (fun single => Nat.lt_of_not_ge fun h => regular ⟨single, h⟩)]
  change ShaReply.argument v.mem (driverSP + 8) 32 =
    Sha256.sha256d (legacyPreimage code tx.body i tag)
  exact ShaReply.reads (by rw [Sha256.sha256d, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256d, Sha256.sha256_length]; decide) grant.byte

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

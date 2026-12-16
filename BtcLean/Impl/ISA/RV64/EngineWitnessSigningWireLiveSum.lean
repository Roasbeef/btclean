import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSumFrame

/-!
  # The two enclosing RV64 hash frames

  Checked claims:
  * The four argument spills spare the driver link and the signing caller.
  * The executable driver and the original stack guard are retained.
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

/-- The driver and both links required to publish the digest. -/
structure DriverHeld (baseMem : Memory) (m : Memory) : Prop where
  /-- The actual double-hash code remains executable. -/
  code : Loaded live old m btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw
    (TextAccess permissions btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
  /-- The guard retains its original installed value. -/
  guard : readLE m (0x6000 + 16) 8 = 0x7000
  /-- The driver has the actual link into the signing routine. -/
  driver : readLE m driverSP 8 = btcdRV64CalcSignatureHashBase + 502
  /-- The signer returns to the base verifier. -/
  signer : readLE m signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The original result buffer remains in the signing frame. -/
  result : readLE m (signingSP + 232) 8 = singlePtr
  /-- The hash driver keeps the caller's earlier verifier frame. -/
  outer : SignerSaved baseMem m

/-- The fresh allocation and all modeled scratch preserve both return
links, the driver text and the preallocated destination. -/
theorem WireSumGrant.held (grant : WireSumGrant baseMem scratch prior s t) :
    DriverHeld baseMem t.mem := by
  have held := grant.req.support
  have low {p : Word} (lo : p.toNat + 8 ≤ 0x7000 ∨ driverSP.toNat ≤ p.toNat)
      (mid : p.toNat + 8 ≤ (driverSP + 8).toNat ∨ (driverSP + 8).toNat + 32 ≤ p.toNat)
      (hi : p.toNat + 8 ≤ sumPtr.toNat) : readLE t.mem p 8 = readLE s.mem p 8 := by
    apply grant.read
    · apply separate (by decide) (hi.trans (by decide))
      rcases lo with lt | gt
      · exact .inr lt
      · exact .inl (le_trans (by decide) gt)
    · exact separate (by decide) (hi.trans (by decide)) mid.symm
    exact separate (by decide) (hi.trans (by decide)) (.inr hi)
  refine ⟨(SigningSerial.driver grant.req.ready.linked).after grant.kept,
    ?_, ?_, ?_, ?_, held.outer.after grant.kept ?_⟩
  · exact (low (by decide) (by decide) (by decide)).trans grant.req.ready.guard
  · exact (low (by decide) (by decide) (by decide)).trans held.driver
  · exact (low (by decide) (by decide) (by decide)).trans held.signer
  · exact (low (by decide) (by decide) (by decide)).trans held.result
  intro a k lo hi
  exact grant.read (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inr (hi.trans (by decide))))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

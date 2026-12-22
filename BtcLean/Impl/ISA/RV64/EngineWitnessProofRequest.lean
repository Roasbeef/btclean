import BtcLean.Impl.ISA.RV64.EngineWitnessProofInputs

/-!
  # RV64 ECDSA request permissions and lengths

  Checked claims:
  * Both parser slices and the 32-byte digest remain readable and in bounds.
  * The stack can hold the crypto frame and the seven argument spills.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The primitive may use the private stack down to the caller's guard. -/
def proofScratch : Nat := cryptoSP.toNat - 0x7000

/-- Signed slice lengths are checked against their actual capacities. -/
def proofSizes (g : State) : Prop :=
  0 < (g.regs 11).toNat ∧ (g.regs 11).toNat ≤ 520 ∧
  (g.regs 11).toNat ≤ (g.regs 12).toNat ∧ (g.regs 14).toNat < 520 ∧
  (g.regs 14).toNat ≤ (g.regs 15).toNat ∧ g.regs 17 = 32 ∧ g.regs 8 = 32

/-- The modeled primitive applies only at the linked call under the
actual stack guard, with readable slices and writable private storage. -/
structure ProofRequest (signature key : Script.Token) (g : State)
    (msgBytes : List UInt8 := Script.Sighash.one.bytes) : Prop where
  /-- The linked method starts here. -/
  pc : g.pc = btcdRV64ECDSAVerifyBase
  /-- The code in the image is present. -/
  code : ProofCode g.mem btcdRV64ECDSAVerifyBase btcdRV64ECDSAVerify
  /-- The primitive resumes the reached helper. -/
  link : g.regs 1 = btcdRV64VerifySigCheckBase + 106
  /-- The active stack and goroutine identify the same caller. -/
  caller : g.regs 2 = cryptoSP ∧ g.regs 27 = 0x6000
  /-- The 224-byte prologue takes the ordinary stack branch. -/
  guard : (readLE g.mem (g.regs 27 + 16) 8).toNat < (g.regs 2 + -96).toNat
  /-- The linked caller passes the measured slice bounds. -/
  bounds : proofSizes g
  /-- Each byte consumed by verification is readable. -/
  readable : Span permissions.readable (g.regs 10) (g.regs 11).toNat ∧
    Span permissions.readable (g.regs 13) (g.regs 14).toNat ∧
    Span permissions.readable (g.regs 16) (g.regs 17).toNat
  /-- The aligned argument slots and the private stack are writable. -/
  writable : (g.regs 2).toNat % 8 = 0 ∧ Span permissions.writable 0x7000 proofScratch ∧
    Span permissions.writable (g.regs 2 + 8) 72
  /-- The argument bytes include the signature without its trailing method. -/
  keyBytes : ShaReply.argument g.mem (g.regs 10) (g.regs 11) = key.data
  /-- The DER slice is the actual prefix of the signature push. -/
  derBytes : ShaReply.argument g.mem (g.regs 13) (g.regs 14) = signature.data.dropLast
  /-- The remaining slice contains the returned digest. -/
  digest : ShaReply.argument g.mem (g.regs 16) (g.regs 17) = msgBytes

/-- The actual parser operands and measured digest result yield a valid request. -/
theorem ProofAt.requestFor {bits : Word} {msgBytes : List UInt8} (state : ProofAt j c g)
    (ret : VerifierDigest u c msgBytes)
    (origin : ProofOrigin m i signature key method a t j bits) :
    ProofRequest signature key g msgBytes := by
  obtain ⟨_, _, _, _, invoke⟩ := state.path
  obtain ⟨kp, kl, kc, dp, dl, dc, hp, hl, hc⟩ := state.argumentsWith origin
  obtain ⟨pub, der⟩ := state.payloadsWith origin
  have pubLen : (t.regs 11).toNat = key.data.length := by
    have := origin.pub.2.2.2.2
    rw [origin.pub.1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have derLen : (t.regs 14 + -1).toNat = signature.data.length - 1 := by
    have := origin.sig.2.2.2.2
    rw [origin.sig.lastOffset.1, List.length_dropLast, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨invoke.pc, state.code, invoke.link, invoke.caller, ?_, ?_, ?_, ?_,
    pub, der, (state.digestOf ret).trans ret.digest⟩
  · rw [invoke.caller.2, state.guard, invoke.caller.1]
    decide
  · rw [proofSizes, kl, kc, dl, dc, hl, hc, ret.slice.2.1, ret.slice.2.2]
    have := origin.sig.2.2.2.2
    exact ⟨pubLen.symm ▸ origin.pub.2.2.2.1, pubLen.symm ▸ origin.pub.2.2.2.2,
      origin.room.1, by omega, origin.room.2, rfl, rfl⟩
  · rw [kp, kl, dp, dl, hp, hl, ret.slice.1, ret.slice.2.1, pubLen, derLen]
    refine ⟨origin.pub.2.1.access, ?_, readable (by decide)⟩
    simpa using origin.sig.2.1.access.field 0 (signature.data.length - 1) (by omega)
  rw [invoke.caller.1]
  exact ⟨by decide, writable (by decide) (by decide), writable (by decide) (by decide)⟩

/-- The clear-flag caller reaches the same measured verification request. -/
theorem ProofAt.requestOf {msgBytes : List UInt8} (state : ProofAt j c g)
    (ret : VerifierDigest u c msgBytes)
    (origin : ProofOrigin m i signature key method a t j) :
    ProofRequest signature key g msgBytes :=
  state.requestFor ret origin

/-- On missing-output SINGLE, the measured operands yield a valid request. -/
theorem ProofAt.requestWith {bits : Word} (state : ProofAt j c g)
    (ret : SingleReturned u b c)
    (origin : ProofOrigin m i signature key method a t j bits) : ProofRequest signature key g :=
  state.requestFor ret.verifier origin

/-- The clear-flag exceptional digest reaches the measured request. -/
theorem ProofAt.request (state : ProofAt j c g) (ret : SingleReturned u b c)
    (origin : ProofOrigin m i signature key method a t j) : ProofRequest signature key g :=
  state.requestWith ret origin

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

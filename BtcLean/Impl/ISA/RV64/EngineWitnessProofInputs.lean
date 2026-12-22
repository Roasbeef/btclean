import BtcLean.Impl.ISA.RV64.EngineWitnessProofAt
import BtcLean.Impl.ISA.Spend.ScriptCrypto

/-!
  # The verified RV64 signing primitive receives the measured bytes

  Checked claims:
  * The key and shortened signature retain their measured capacities.
  * The actual digest survives the two helper entries byte for byte.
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

/-- All nine primitive arguments come from the entered parser and the digest return. -/
theorem ProofAt.argumentsWith {bits : Word} (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j bits) :
    g.regs 10 = t.regs 10 ∧ g.regs 11 = t.regs 11 ∧ g.regs 12 = t.regs 12 ∧
    g.regs 13 = t.regs 13 ∧ g.regs 14 = t.regs 14 + -1 ∧ g.regs 15 = t.regs 15 ∧
    g.regs 16 = c.regs 10 ∧ g.regs 17 = c.regs 11 ∧ g.regs 8 = c.regs 12 := by
  obtain ⟨e, f, dispatch, route, invoke⟩ := state.path
  obtain ⟨_, _, _, ⟨dp, dl, dc⟩, ⟨kp, kl, kc⟩, _⟩ := origin.fields
  obtain ⟨k, l, n, d, h, z, digest⟩ := invoke.args
  have top := state.upper
  unfold ProofUpper at top
  simp (disch := decide) only [top] at k l n d h z
  exact ⟨k.trans kp, l.trans kl, n.trans kc, d.trans dp, h.trans dl, z.trans dc, digest⟩

/-- The clear-flag caller uses the same nine registers. -/
theorem ProofAt.arguments (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j) :
    g.regs 10 = t.regs 10 ∧ g.regs 11 = t.regs 11 ∧ g.regs 12 = t.regs 12 ∧
    g.regs 13 = t.regs 13 ∧ g.regs 14 = t.regs 14 + -1 ∧ g.regs 15 = t.regs 15 ∧
    g.regs 16 = c.regs 10 ∧ g.regs 17 = c.regs 11 ∧ g.regs 8 = c.regs 12 :=
  state.argumentsWith origin

/-- The crypto helper reads all 32 bytes of the same digest returned at +76. -/
theorem ProofAt.digestOf {msgBytes : List UInt8} (state : ProofAt j c g)
    (ret : VerifierDigest u c msgBytes) :
    ShaReply.argument g.mem (g.regs 16) (g.regs 17) =
      ShaReply.argument c.mem (c.regs 10) (c.regs 11) := by
  obtain ⟨e, f, dispatch, route, invoke⟩ := state.path
  obtain ⟨_, _, _, _, _, _, ptr, len, _⟩ := invoke.args
  rw [ptr, len, ret.slice.1, ret.slice.2.1]
  have frame := invoke.frame dispatch route
  have gap : DisjointRead cryptoSP 264 singlePtr 32 :=
    separate (by decide) (by decide) (by decide)
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext i
  rw [frame.byte gap i.isLt]

/-- On missing-output SINGLE, the helper reads all 32 returned bytes. -/
theorem ProofAt.digest (state : ProofAt j c g) (ret : SingleReturned u b c) :
    ShaReply.argument g.mem (g.regs 16) (g.regs 17) =
      ShaReply.argument c.mem (c.regs 10) (c.regs 11) :=
  state.digestOf ret.verifier

/-- The actual public key and DER prefix agree with the two selected pushes. -/
theorem ProofAt.payloadsWith {bits : Word} (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j bits) :
    ShaReply.argument g.mem (g.regs 10) (g.regs 11) = key.data ∧
    ShaReply.argument g.mem (g.regs 13) (g.regs 14) = signature.data.dropLast := by
  obtain ⟨kp, kl, _, dp, dl, _⟩ := state.argumentsWith origin
  rw [kp, kl, dp, dl]
  have kept := origin.site.kept.trans state.kept
  refine ⟨ShaReply.reads origin.pub.1 (origin.pub.2.1.limit.trans_le (by decide))
    (origin.pub.2.1.after kept), ?_⟩
  apply ShaReply.reads origin.sig.lastOffset.1
  · rw [List.length_dropLast]
    have := origin.sig.2.1.limit
    omega
  intro k hk
  rw [List.getElem_dropLast]
  exact origin.sig.2.1.after kept _ _

/-- The clear-flag caller supplies the original key and signature prefix. -/
theorem ProofAt.payloads (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j) :
    ShaReply.argument g.mem (g.regs 10) (g.regs 11) = key.data ∧
    ShaReply.argument g.mem (g.regs 13) (g.regs 14) = signature.data.dropLast :=
  state.payloadsWith origin

/-- The memory-based crypto response evaluates the actual three arguments. -/
def proofVerdict (g : State) : Bool :=
  ScriptCrypto.verify g.mem (g.regs 10) (g.regs 11) (g.regs 13) (g.regs 14)
    (g.regs 16) (g.regs 17)

/-- The primitive on the reached arguments agrees with the independent
verification check on the earlier receiver and digest. -/
theorem ProofAt.agreesWith {verdict : Bool} (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j)
    (forward : ShaReply.argument g.mem (g.regs 16) (g.regs 17) =
      ShaReply.argument c.mem (c.regs 10) (c.regs 11))
    (actual : LegacyVerifier.At x.mem (x.regs 10 - 8) body i h signature.data key.data method)
    (digest : ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
      (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes)
    (expected : verdict = Secp256k1.Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 10 + 56))
      (TxRead.slice x.mem (x.regs 10 + 32)) (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes) :
    proofVerdict g = verdict := by
  obtain ⟨pub, der⟩ := state.payloads origin
  refine ScriptCrypto.verify_agrees (pub.trans actual.key.symm) (der.trans actual.encoding.symm)
    (forward.trans digest) ?_
  rw [show x.regs 10 - 8 + 64 = x.regs 10 + 56 by bv_decide,
    show x.regs 10 - 8 + 40 = x.regs 10 + 32 by bv_decide]
  exact expected

/-- On missing-output SINGLE, the primitive on the reached arguments agrees with the independent
verification check on the earlier receiver and digest. -/
theorem ProofAt.agrees {verdict : Bool} (state : ProofAt j c g)
    (origin : ProofOrigin m i signature key method a t j) (ret : SingleReturned u b c)
    (actual : LegacyVerifier.At x.mem (x.regs 10 - 8) body i h signature.data key.data method)
    (digest : ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
      (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes)
    (expected : verdict = Secp256k1.Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 10 + 56))
      (TxRead.slice x.mem (x.regs 10 + 32)) (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes) :
    proofVerdict g = verdict :=
  state.agreesWith origin (state.digest ret) actual digest expected

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

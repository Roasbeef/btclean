import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDispatch

/-!
  # RV64 Core's signature verification image

  The key verifier and DER parser reach their crypto services at the
  actual linked entries. Their shared GOT word names the static context
  pointer. That second pointer names the object with both callback
  relocations applied.

  Checked claims:
  * Both pointer loads lead to the installed static context.
  * Each crypto entry is bound to the bytes extracted at its own address.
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


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {script signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequenceFixture (imageIndex executable readable writable)
open Tokenizer (Keeps)
open Core.SequencePool (signatureBuffer)

variable {digest : Hash256}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Loading both pointers follows the linked indirection to the
208-byte context, which the caller can read and cannot write. -/
theorem ScriptImage.context (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase ∧
    readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase ∧
    Text.Mapped coreRV64SecpContextBase coreRV64SecpContextLoaded m ∧
    coreRV64SecpContextLoaded.size = 208 ∧ Span permissions.readable coreRV64SecpContextBase 208 ∧
    Span (fun a => ¬permissions.writable a) coreRV64SecpContextBase 208 := by
  have got : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextGOTTarget :=
    h.field size rfl (by decide)
  have slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextTarget :=
    h.field size rfl (by decide)
  refine ⟨got, slot,
    h.mapped size (imageIndex coreRV64SecpContextBase) rfl (by decide), rfl,
    readable (by decide), ?_⟩
  apply EngineWitness.interval (by decide)
  intro a lo hi
  simp only [permissions]
  have base : coreRV64SecpContextBase.toNat = 0xce7230 := rfl
  omega

/-- The two parser entries, the normalization entry and verification
entry retain their pinned bodies in the protected image. -/
theorem ScriptImage.crypto (h : ScriptImage script m) (size : script.length ≤ 10000) :
    Text.Mapped coreRV64SecpPubKeyParseBase coreRV64SecpPubKeyParse m ∧
    Text.Mapped coreRV64SecpParseCompactBase coreRV64SecpParseCompact m ∧
    Text.Mapped coreRV64SecpSignatureNormalizeBase coreRV64SecpSignatureNormalize m ∧
    Text.Mapped coreRV64SecpVerifyBase coreRV64SecpVerify m :=
  ⟨h.mapped size (imageIndex coreRV64SecpPubKeyParseBase) rfl (by decide +kernel),
    h.mapped size (imageIndex coreRV64SecpParseCompactBase) rfl (by decide),
    h.mapped size (imageIndex coreRV64SecpSignatureNormalizeBase) rfl (by decide),
    h.mapped size (imageIndex coreRV64SecpVerifyBase) rfl (by decide +kernel)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

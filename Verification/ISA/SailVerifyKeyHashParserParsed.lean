import SailVerifyKeyHashParserCalls

/-!
  # The paired lax DER path

  Checked claims:
  * Starting with the measured key and signature, all
    admitted first and second scalar paths preserve the
    actual request and return, including an overflow reset.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequencePool (move)
open Core.SecpParse (LaxFields Faithful compactField keptDigits)

variable {s t u v w a b c d e f g j k l n o out : State}
  {left right signature key hash : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {upper : Bool} {ptr : Word} {len : Nat}

/-- The actual public key and parser requests are followed by
the measured width and range tests and the paired DER return. -/
def Parsed (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ PairedPath s v ∧ PairedPath v t ∧
    ∃ w a b c d e g, PublicReply encode t w ∧ AtDer encode signature key v t w a ∧
      PairedPath w a ∧ AtCompact a b ∧ PairedPath a b ∧
      CompactReply b c ∧ PairReply sig b c ∧ Slots left right pad skip a c d e ∧
      Calls sig left right a e g ∧
      ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out ∧ SigReturn g out

/-- All parser replies keep the paired execution and code bytes
up to the verified parser epilogue on this same call. -/
theorem parse (images : Loaded permissions Images s.mem)
    (run : Lax.Run encode sig signature key left right pad skip s v t out) :
    Parsed encode sig signature key left right pad skip s v t out ∧
    Loaded permissions Images out.mem := by
  obtain ⟨start, req, w, a, b, c, d, e, g, reply, entry, init, clear, zero, first, second,
    requests, done⟩ := run
  obtain ⟨dispatch, prologue, here⟩ := publicKey images start req
  obtain ⟨der, initPath, after⟩ := initializePair here req entry init clear
  obtain ⟨fields, ready⟩ := slots after first second
  obtain ⟨sent, linked⟩ := calls ready requests
  obtain ⟨ret, kept⟩ := ending linked .refl done.path
  exact ⟨⟨start, req, dispatch, prologue, w, a, b, c, d, e, g, reply, entry, der, init,
    initPath, clear, zero, fields, sent, done, ret⟩, kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.parse

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

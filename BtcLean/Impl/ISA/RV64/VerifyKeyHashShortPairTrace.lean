import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortPair

/-!
  # RV64 short-form DER parsing through its actual return

  The parser first clears the compact input and then fills it
  from the two measured INTEGERs. Every call admits a response,
  and each permitted reply resumes the same linked caller.

  Checked claims:
  * Both scans and copies lead to the second compact request.
  * The key and compact signature are present together at return.
  * The universal path has a concrete witness.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}


/-- The key request and both compact calls have responses, and every
admitted sequence reaches the actual return from DER parsing. -/
def Checked (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ (∃ w, PublicReply encode t w) ∧
    ∀ w, PublicReply encode t w → ∃ a b, AtDer encode signature key v t w a ∧ AtCompact a b ∧
      (∃ c, CompactReply b c) ∧ ∀ c, CompactReply b c → PairReply sig b c ∧
        ∃ d e f, Left left right pad skip a c d ∧ Right left right pad skip a d e ∧
          AtPair (compactField left) (compactField right) a e f ∧
          (∃ g, PairReply sig f g) ∧
            ∀ g, PairReply sig f g →
              ∃ out, ParsedDer encode sig key (compactField left) (compactField right) v t a g out

/-- All three replies, the two checked copies and the restored verifier
belong to a single reached path with the same arguments. -/
def Run (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧
    ∃ w a b c d e f g, PublicReply encode t w ∧ AtDer encode signature key v t w a ∧
      AtCompact a b ∧ CompactReply b c ∧ PairReply sig b c ∧
      Left left right pad skip a c d ∧
      Right left right pad skip a d e ∧
      AtPair (compactField left) (compactField right) a e f ∧ PairReply sig f g ∧
      ParsedDer encode sig key (compactField left) (compactField right) v t a g out

/-- Nonempty response sets at every step give a concrete path ending at
the verifier's next instruction with both objects installed. -/
theorem Checked.witness (run : Checked encode sig signature key left right pad skip s v t) :
    ∃ out, Run encode sig signature key left right pad skip s v t out := by
  obtain ⟨start, request, ⟨w, pub⟩, first⟩ := run
  obtain ⟨a, b, der, init, ⟨c, cleared⟩, second⟩ := first w pub
  obtain ⟨zeroes, d, e, f, lcopy, rcopy, call, ⟨g, reply⟩, third⟩ := second c cleared
  obtain ⟨out, done⟩ := third g reply
  exact ⟨out, start, request, w, a, b, c, d, e, f, g, pub, der, init, cleared, zeroes, lcopy,
    rcopy, call, reply, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A parsed key and two in-range, short-form DER fields reach the
verifier with both measured objects for every admitted reply. -/
theorem parse (start : CheckerResumed hash signature key ptr address array
    r q digest s) (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (good : Spend.keyParses key = true) (pair : ShortPair signature.dropLast left right pad skip)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    ∃ v t, Checked encode sig signature key left right pad skip s v t := by
  have bound : key.length ≤ 65 := by have := keyCopyLength shape; omega
  obtain ⟨v, t, h⟩ := start.parse size shape
  have request := h.request start.memory.inputs.image size bound
  refine ⟨v, t, h, request, request.reply bound encode, ?_⟩
  intro w pub
  obtain ⟨a, der⟩ := h.der start size bound limit request good pub
  obtain ⟨b, init⟩ := der.initialize start h size
  refine ⟨a, b, der, init, compactReply init.request, ?_⟩
  intro c cleared
  obtain ⟨d, lcopy⟩ := copyLeft init start h der size pair cleared
  obtain ⟨e, rcopy⟩ := lcopy.copyRight start h der size pair
  obtain ⟨f, call⟩ := rcopy.request start h der size pair
  exact ⟨cleared.pair rep, d, e, f, lcopy, rcopy, call, call.reply pair.compactPair sig,
    fun _ => success call start h der size good pair lo hi⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

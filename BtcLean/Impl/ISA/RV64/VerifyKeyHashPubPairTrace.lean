import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairReturn

/-!
  # Both parsed objects at the RV64 verifier

  From the actual hash return, every valid sequence of parser
  responses reaches the DER return with the two exact objects.
  Each request also has a concrete response.

  Checked claims:
  * The verifier reaches both parsed objects for all three admitted replies.
  * The same run witnesses all three calls, both copies and the DER return.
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

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

/-- The key request and both compact calls have responses, and every
admitted sequence reaches the actual return from DER parsing. -/
def PairChecked (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ (∃ w, PublicReply encode t w) ∧
    ∀ w, PublicReply encode t w → ∃ a b, AtDer encode signature key v t w a ∧ AtCompact a b ∧
      (∃ c, CompactReply b c) ∧ ∀ c, CompactReply b c → PairReply sig b c ∧
        ∃ d e f, AfterLeft left right a c d ∧ AfterRight left right a d e ∧
          AtPair left right a e f ∧ (∃ g, PairReply sig f g) ∧
            ∀ g, PairReply sig f g → ∃ out, ParsedDer encode sig key left right v t a g out

/-- All three replies, the two checked copies and the restored verifier
belong to a single reached path with the same arguments. -/
def PairRun (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧
    ∃ w a b c d e f g, PublicReply encode t w ∧ AtDer encode signature key v t w a ∧
      AtCompact a b ∧ CompactReply b c ∧ PairReply sig b c ∧ AfterLeft left right a c d ∧
      AfterRight left right a d e ∧ AtPair left right a e f ∧ PairReply sig f g ∧
      ParsedDer encode sig key left right v t a g out

/-- Nonempty response sets at every step give a concrete path ending at
the verifier's next instruction with both objects installed. -/
theorem PairChecked.witness (run : PairChecked encode sig signature key left right s v t) :
    ∃ out, PairRun encode sig signature key left right s v t out := by
  obtain ⟨start, request, ⟨w, pub⟩, first⟩ := run
  obtain ⟨a, b, der, init, ⟨c, cleared⟩, second⟩ := first w pub
  obtain ⟨zeroes, d, e, f, lcopy, rcopy, call, ⟨g, reply⟩, third⟩ := second c cleared
  obtain ⟨out, done⟩ := third g reply
  exact ⟨out, start, request, w, a, b, c, d, e, f, g, pub, der, init, cleared, zeroes, lcopy,
    rcopy, call, reply, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A parsed key and two full-width, in-range DER fields reach the
verifier with both measured objects for every admitted reply. -/
theorem CheckerResumed.parsePair (start : CheckerResumed hash signature key ptr address array
    r q digest s) (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (good : Spend.keyParses key = true) (pair : Pair32 signature.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    ∃ v t, PairChecked encode sig signature key left right s v t := by
  have bound : key.length ≤ 65 := by have := keyCopyLength shape; omega
  obtain ⟨v, t, h⟩ := start.parse size shape
  have request := h.request start.memory.inputs.image size bound
  refine ⟨v, t, h, request, request.reply bound encode, ?_⟩
  intro w pub
  obtain ⟨a, der⟩ := h.der start size bound limit request good pub
  obtain ⟨b, init⟩ := der.initialize start h size
  refine ⟨a, b, der, init, compactReply init.request, ?_⟩
  intro c cleared
  obtain ⟨d, lcopy⟩ := init.copyLeft start h der size pair first cleared
  obtain ⟨e, rcopy⟩ := lcopy.copyRight start h der size pair second
  obtain ⟨f, call⟩ := rcopy.request start h der size pair
  exact ⟨cleared.pair rep, d, e, f, lcopy, rcopy, call, call.reply pair sig,
    fun _ => call.success start h der size good pair lo hi⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

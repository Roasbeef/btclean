import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxThrough

/-!
  # Completing the lax DER parse on RV64

  Checked claims:
  * Every admitted response reaches both retained fields, with one witnessed path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Strict (Through Done Path)

/-- The key request and the compact calls have responses, and every
admitted sequence reaches the actual return from DER parsing. -/
def Checked (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧ (∃ w, PublicReply encode t w) ∧
    ∀ w, PublicReply encode t w → ∃ a b, AtDer encode signature key v t w a ∧ AtCompact a b ∧
      (∃ c, CompactReply b c) ∧ ∀ c, CompactReply b c → PairReply sig b c ∧
        ∃ d e, Upper left right pad skip a c d ∧ Staged left right skip a d e ∧
          Strict.Through sig left right a e (Done encode sig key left right v t a)

/-- All replies, the measured copies and the restored verifier
belong to a single reached path with the same arguments. -/
def Run (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (signature key left right : List UInt8) (pad skip : Nat)
    (s v t out : State) : Prop :=
  AtPubParse key s v t ∧ PublicRequest key t ∧
    ∃ w a b c d e g, PublicReply encode t w ∧ AtDer encode signature key v t w a ∧
      AtCompact a b ∧ CompactReply b c ∧ PairReply sig b c ∧
      Upper left right pad skip a c d ∧ Staged left right skip a d e ∧
      Strict.Path sig left right a e g ∧
      ParsedDer encode sig key (compactField (keptDigits left right))
        (compactField (keptDigits right left)) v t a g out

/-- Nonempty response sets at every step give a concrete path ending at
the verifier's next instruction with both objects installed. -/
theorem Checked.witness (run : Checked encode sig signature key left right pad skip s v t) :
    ∃ out, Run encode sig signature key left right pad skip s v t out := by
  obtain ⟨start, request, ⟨w, pub⟩, first⟩ := run
  obtain ⟨a, b, der, init, ⟨c, cleared⟩, second⟩ := first w pub
  obtain ⟨zeroes, d, e, firstField, secondField, next⟩ := second c cleared
  obtain ⟨g, path, out, done⟩ := next.witness
  exact ⟨out, start, request, w, a, b, c, d, e, g, pub, der, init, cleared, zeroes, firstField,
    secondField, path, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A parsed key and any lax DER encoding reach the
verifier with both measured objects for every admitted reply. -/
theorem parse (start : CheckerResumed hash signature key ptr address array
    r q digest s) (rep : Faithful encode sig) (size : hash.length = 20)
    (shape : Spend.HasKeyShape key) (limit : signature.length ≤ 520)
    (good : Spend.keyParses key = true)
    (pair : LaxFields signature.dropLast left right pad skip) :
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
  obtain ⟨d, e, second, result⟩ := stage init start h der size limit pair cleared
  exact ⟨cleared.pair rep, d, e, second, result, result.through start h der size good pair⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

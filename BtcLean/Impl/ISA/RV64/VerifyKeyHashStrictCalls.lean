import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictSuccess

/-!
  # RV64 witnesses for each compact reply sequence

  The filled request can be absent, sufficient or followed by
  a reset. The width and group-order checks determine the exact
  sequence. Every invocation has a nonempty response set.

  Checked claims:
  * The final reached response is the input of the continuation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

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

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.SecpParse (CompactResult compactResult compactCode compactBody compactField_length
  retained_bound reset_digits)
variable {reset : Bool} {z y : State}

/-- The clearing service receives two zero fields, admits a reply,
and every allowed reply establishes the required continuation. -/
def ResetThrough (sig : Nat → Nat → Vector UInt8 64) (a e : State)
    (P : State → Prop) : Prop :=
  ∃ f, Request true (compactField []) (compactField []) a e f ∧
    (∃ g, PairReply sig f g) ∧ ∀ g, PairReply sig f g → P g

/-- Width and value are tested separately. Excessive width reaches
the zeroing call directly. A fitting width first reaches the normal
compact call, which can itself select the zeroing call. -/
def Through (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (a e : State) (P : State → Prop) : Prop :=
  if left.length ≤ 32 ∧ right.length ≤ 32 then
    ∃ f, Request false (compactField left) (compactField right) a e f ∧
      (∃ g, PairReply sig f g) ∧ ∀ g, PairReply sig f g →
        if natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder then P g
        else ResetThrough sig a g P
  else ResetThrough sig a e P

/-- One concrete call reads the actual zeroed bytes and resumes at
the distinct clearing return link. -/
def ResetPath (sig : Nat → Nat → Vector UInt8 64) (a e g : State) : Prop :=
  ∃ f, Request true (compactField []) (compactField []) a e f ∧ PairReply sig f g

/-- A concrete trace records both responses on a range failure,
the sole normal response on success or the sole reset after excess width. -/
def Path (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (a e g : State) : Prop :=
  if left.length ≤ 32 ∧ right.length ≤ 32 then
    ∃ f z, Request false (compactField left) (compactField right) a e f ∧
      PairReply sig f z ∧
        if natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder then z = g
        else ResetPath sig a z g
  else ResetPath sig a e g

variable {P : State → Prop}

/-- The clearing response set contains a concrete checked witness. -/
theorem ResetThrough.witness (run : ResetThrough sig a e P) :
    ∃ g, ResetPath sig a e g ∧ P g := by
  obtain ⟨f, call, ⟨g, reply⟩, next⟩ := run
  exact ⟨g, ⟨f, call, reply⟩, next g reply⟩

/-- Every combination of width and value branches admits an actual
path ending at the same state used by the continuation. -/
theorem Through.witness (run : Through sig left right a e P) :
    ∃ g, Path sig left right a e g ∧ P g := by
  unfold Through at run
  by_cases fits : left.length ≤ 32 ∧ right.length ≤ 32
  · rw [ite_eq_left fits] at run
    obtain ⟨f, call, ⟨g, reply⟩, next⟩ := run
    specialize next g reply
    by_cases small : natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder
    · rw [ite_eq_left small] at next
      refine ⟨g, ?_, next⟩
      simp only [Path, ite_eq_left fits, ite_eq_left small]
      exact ⟨f, g, call, reply, rfl⟩
    rw [ite_eq_right small] at next
    obtain ⟨z, path, done⟩ := next.witness
    refine ⟨z, ?_, done⟩
    simp only [Path, ite_eq_left fits, ite_eq_right small]
    exact ⟨f, g, call, reply, path⟩
  rw [ite_eq_right fits] at run
  simpa only [Path, ite_eq_right fits] using run.witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

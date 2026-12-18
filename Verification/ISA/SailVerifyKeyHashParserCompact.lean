import SailVerifyKeyHashParserSlots

/-!
  # The measured normal and reset compact requests

  Checked claims:
  * Each permitted response to the actual parser request
    preserves executable memory and the paired path
    from the staged fields.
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
variable {reset : Bool}

/-- The original compact parser request and reply are joined by
a paired client path up to the linked request. -/
def Compact (sig : Nat → Nat → Vector UInt8 64) (reset : Bool) (left right : List UInt8)
    (a e g : State) : Prop :=
  ∃ f, Strict.Request reset left right a e f ∧ PairedPath e f ∧ PairReply sig f g

/-- The real parser scratch range and object are disjoint from
every code image on either the regular or clearing call. -/
theorem compact (images : Loaded permissions Images e.mem)
    (call : Strict.Request reset left right a e f) (reply : PairReply sig f g) :
    Compact sig reset left right a e g ∧ Loaded permissions Images g.mem := by
  obtain ⟨kept, path⟩ := CoreSequence.paired images (checked call.path)
  obtain ⟨_, _, _, effect⟩ := id reply
  exact ⟨⟨f, call, path (by rw [call.request.pc]; decide), reply⟩,
    parserImages kept call.request.scratch.2.2 call.request.dest effect⟩

/-- The measured reset request supplies two empty compact fields. -/
theorem resetPath (images : Loaded permissions Images e.mem)
    (run : Strict.ResetPath sig a e g) :
    Compact sig true (compactField []) (compactField []) a e g ∧
    Loaded permissions Images g.mem := by
  obtain ⟨_, req, reply⟩ := run
  exact compact images req reply

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.compact
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.resetPath

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

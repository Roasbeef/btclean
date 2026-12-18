import SailVerifyKeyHashParserCompact

/-!
  # The checked compact overflow branches

  Checked claims:
  * An oversized field takes the clearing call directly.
    A fitting field outside the group order first receives
    the original failed compact reply and then resets.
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

/-- The significant widths and values select the measured normal
and clearing responses in their original program order. -/
def Calls (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (a e g : State) : Prop :=
  if left.length ≤ 32 ∧ right.length ≤ 32 then
    ∃ z, Compact sig false (compactField left) (compactField right) a e z ∧
      if natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder then z = g
      else Compact sig true (compactField []) (compactField []) a z g
  else Compact sig true (compactField []) (compactField []) a e g

/-- Every permitted parser path is paired up to its last reply
and retains the loaded images for the DER epilogue. -/
theorem calls (images : Loaded permissions Images e.mem)
    (run : Strict.Path sig left right a e g) :
    Calls sig left right a e g ∧ Loaded permissions Images g.mem := by
  unfold Strict.Path at run
  unfold Calls
  split at run <;> rename_i fits
  · rw [ite_eq_left fits]
    obtain ⟨f, z, req, answer, tail⟩ := run
    obtain ⟨sent, kept⟩ := compact images req answer
    split at tail <;> rename_i within
    · subst z
      exact ⟨⟨g, sent, by rw [ite_eq_left within]⟩, kept⟩
    obtain ⟨reply, ready⟩ := resetPath kept tail
    exact ⟨⟨z, sent, by rw [ite_eq_right within]; exact reply⟩, ready⟩
  rw [ite_eq_right fits]
  exact resetPath images run

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.calls

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

import SailVerifyKeyHashParserRoute

/-!
  # Pairing both significant scalar fields

  Checked claims:
  * The measured long or short length and padding scans
    start from the cleared slots. An empty upper field
    bypasses the second copy entirely.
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
open Core.SequencePool (signatureBuffer)

/-- The first path starts at the actual stripped payload pointer.
The upper field has its own no-copy path at length zero. -/
def Slots (left right : List UInt8) (pad skip : Nat) (a c d e : State) : Prop :=
  Lax.Upper left right pad skip a c d ∧ Lax.Staged left right skip a d e ∧
    (∃ i, Lax.Source c.mem (signatureBuffer + word i) left pad ∧
      Route false (signatureBuffer + word i + word pad) left.length c d) ∧
    if skip + right.length = 0 then PairedPath d e
    else Route true (d.regs 9 + d.regs 22 + word skip) right.length d e

/-- Both originally checked significant suffixes supply paired
field tests and retain every image for the compact dispatch. -/
theorem slots (images : Loaded permissions Images c.mem)
    (first : Lax.Upper left right pad skip a c d) (second : Lax.Staged left right skip a d e) :
    Slots left right pad skip a c d e ∧ Loaded permissions Images e.mem := by
  obtain ⟨i, source, initial⟩ := first.path
  obtain ⟨lower, here⟩ := route images initial (by rw [first.pc]; split <;> decide)
  have even : e.pc.toNat % 2 = 0 := by
    have ready := second.ready
    split at ready
    · rw [ready.1]
      split <;> decide
    rw [ready]
    decide
  have tail := second.path
  split at tail <;> rename_i empty
  · obtain ⟨after, path⟩ := CoreSequence.paired here (checked tail)
    exact ⟨⟨first, second, ⟨i, source, lower⟩, by rw [ite_eq_left empty]; exact path even⟩,
      after⟩
  obtain ⟨higher, after⟩ := route here tail even
  exact ⟨⟨first, second, ⟨i, source, lower⟩, by rw [ite_eq_right empty]; exact higher⟩, after⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.slots

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

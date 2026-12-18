import SailVerifyKeyHashParserExecution
import BtcLean.Impl.ISA.Spend.LegacyHashLaxVerdicts

/-!
  # Maximum-length signatures at the paired public caller

  Checked claims:
  * The two successful long encodings and the two rejected
    encodings each give their independent public outcome under
    every faithful representation and admitted response.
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

open Spend.LegacyHashExample
open Core.SecpParse (Faithful)

/-- The selected transaction, independent script result and
paired public return refer to the same 520-byte signature. -/
def Example (f : Fixture) (method : UInt8) (ok : Bool) : Prop :=
  LaxExample f method ok ∧
    ∀ encode sig, Faithful encode sig →
      Outcome encode sig f.tx 2 f.coin f.input f.hash f.signature f.key method ok

/-- The fixture supplies the original ordered coins, input,
key shape and hash commitment at the paired caller. -/
theorem exampleOf {f : Fixture} {method : UInt8} {ok : Bool}
    (fields : LaxExample f method ok) : Example f method ok := by
  refine ⟨fields, ?_⟩
  intro encode sig rep
  obtain ⟨⟨_, weight, member⟩, ordered, spent, _, _, last, _, _, expected⟩ := fields
  rw [← expected]
  exact outcome rep weight member ordered f.selected spent f.seq f.pk f.size f.same f.good last

/-- Both valid encodings pass. An order scalar and a malformed
INTEGER length reject under their respective methods. -/
theorem examples :
    Example laxAll 1 true ∧ Example laxSingle 0x83 true ∧
    Example laxOrder 1 false ∧ Example laxMalformed 0x83 false := by
  obtain ⟨a, b, c, d⟩ := lax_examples
  exact ⟨exampleOf a, exampleOf b, exampleOf c, exampleOf d⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.exampleOf
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.examples

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

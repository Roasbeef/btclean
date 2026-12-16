import BtcLean.Impl.ISA.X86.VerifyUnlockStrictLast
import BtcLean.Impl.ISA.Core.SecpLaxResult

/-!
  # The final compact parser request on a lax x86-64 item

  A direct success follows one request on the two retained slots.
  Overflow instead ends with a reset call on two all-zero slots.

  Checked claims:
  * The last compact request admits a response and every response
    yields the checked DER return with the actual retained values.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- An actual final call supplies a witness and the checked DER
exit for every allowed reply. -/
theorem StrictRequest.laxLast [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictRequest (strictReset left right)
      (compactField (keptDigits left right) ++ compactField (keptDigits right left)) b e t s)
    (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : LaxFields signature.dropLast left right x z)
    (sig : Nat → Nat → Vector UInt8 64) :
    StrictLast sig left right y b e t :=
  ⟨s, h, h.reply sig, fun _ reply => h.successFor entry source size pair.compactPair reply⟩

/-- A cleared 64-byte reset supplies the final pair whenever a
significant value exceeds the compact scalar bound. -/
theorem StrictRequest.laxLastReset [supplied : Core.CallerMemory (BitVec 64)]
    (h : StrictRequest true zero b e t s)
    (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (pair : LaxFields signature.dropLast left right x z)
    (bad : ¬(natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder))
    (sig : Nat → Nat → Vector UInt8 64) :
    StrictLast sig left right y b e t := by
  apply StrictRequest.laxLast (s := s) _ entry source size pair sig
  rw [strictReset, decide_eq_true bad, (reset_digits bad).1, (reset_digits bad).2, empty_fields]
  exact h

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

import SailVerifyKeyHashWriterPath

/-!
  # Transporting a signing continuation through actual writes

  Checked claims:
  * The original response quantifiers remain outside the next
    phase. Every response has its own measured incoming path.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool}

/-- A finite client trace followed by one admitted writer reply
gives a path through that exact call and argument. -/
theorem send (trace : CheckedTrace permissions s t) (request : Request bytes chunk ret t)
    (reply : Reply t u) : Path s u :=
  (segment trace).tail (.inr (.inl ⟨bytes, chunk, ret, request, reply⟩))

/-- Extend a continuation on each reached response, without
changing the original pre-call bytes or transmitted argument. -/
theorem write (run : WriteThrough bytes chunk ret s P)
    (step : ∀ t, Path s t → P t → Q t) : WriteThrough bytes chunk ret s Q := by
  obtain ⟨call, trace, request, after⟩ := run
  exact ⟨call, trace, request, fun t reply => step t (send trace request reply) (after t reply)⟩

/-- The actual finalization request is on each response path
to the supplied continuation. -/
theorem finalize (run : FinalThrough bytes ret s P)
    (step : ∀ t, Path s t → P t → Q t) : FinalThrough bytes ret s Q := by
  obtain ⟨call, trace, request, after⟩ := run
  refine ⟨call, trace, request, ?_⟩
  intro t reply
  exact step t ((segment trace).tail (.inr (.inr (.inl ⟨bytes, ret, request, reply⟩))))
    (after t reply)

/-- The clear request reaches the original responder with the
measured result pointer and preserves the reached continuation. -/
theorem clear (run : ClearPath s t) : Path s t := by
  obtain ⟨call, trace, request, reply⟩ := run
  exact (segment trace).tail (.inr (.inr (.inr ⟨request, reply⟩)))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.send
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.write
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.finalize
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.clear

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

import BtcLean.Impl.ISA.RV64.EngineCandidateMemory
import BtcLean.Impl.ISA.RV64.EngineMalformedReturn
import BtcLean.Impl.ISA.RV64.EnginePushInvalid

/-!
  # Scanner access to the RV64 unlocking slice

  The push-only scan uses a different stack frame from the ordinary
  parser. It reads the same script bytes and the opcode number at the
  start of each linked record.

  Checked claims:
  * The full linked scanner image and the opcode fields are available
    in the selected witness caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine

set_option maxRecDepth 65536

private theorem executable {a : Word} {n : Nat}
    (ok : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000) :
    Span permissions.executable a n := by
  refine interval (by omega) ?_
  intro x lo hi
  exact ⟨ok.1.trans lo, hi.trans_le ok.2⟩

private theorem opcode (op : UInt8) :
    DataAccess permissions.readable (record btcdRV64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have low : op.toBitVec.toNat = op.toNat := rfl
  have atRecord : (record btcdRV64OpcodesBase op).toNat = 0xa74aa0 + op.toNat * 32 := by
    simp only [record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, low]
    change (0xa74aa0 + (op.toNat % 2 ^ 64 * 32) % 2 ^ 64) % 2 ^ 64 = _
    omega
  refine ⟨Nat.mod_one _, readable ?_⟩
  rw [atRecord]
  norm_num
  omega

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory}

/-- The installed memory maps the exact push-only routine and permits
fetches from it and reads of the opcode byte in every record. -/
theorem pushImage (caller : WitnessCaller m i count n sig pk images) :
    PushImage permissions live m old :=
  ⟨⟨caller.1.mapped (i := 26) rfl, ⟨by decide, executable (by decide)⟩,
    high (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩, opcode⟩

/-- The push-only scanner can process the selected scriptSig up to the
script size limit, whether or not the last token is complete. -/
theorem pushInput (caller : WitnessCaller m i count n sig pk images)
    (small : sig.length ≤ 10000) (image : ParserImage permissions live m old 0x6000)
    (free : StackClear live old) :
    PushInput permissions live m old 0x6000 0xc000 (word sig.length) sig := by
  have scanner := pushImage caller
  by_cases good : Parses sig
  · have ctx := Split.parsed (data := 0xc000) (by decide) (by decide)
      (SplitFixture.unlockingIn caller.1) good small
    exact ⟨ctx.pushAccess image scanner free, ctx.outside, ctx.backing,
      ctx.contents, by omega, ctx.fits, ctx.limit⟩
  have ctx := Malformed.invalid (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) good small
  exact ⟨ctx.pushAccess image scanner free, ctx.outside, ctx.backing,
    ctx.contents, by omega, ctx.fits, ctx.limit⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.Candidate

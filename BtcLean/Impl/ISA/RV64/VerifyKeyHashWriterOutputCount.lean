import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountCall
import BtcLean.Impl.ISA.Core.LegacyOutputStream
import BtcLean.Impl.ISA.Core.LegacyOutputBytes

/-!
  # RV64 SIGHASH_ALL output count

  The transaction retains the original output vector. The linked
  multiply takes the low word of the scaled address difference.
  The transaction size bound rules out a negative count.

  Checked claims:
  * Method one selects the full output vector.
  * The CompactSize helper sees its actual length on entry.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open BtcLean.Serialize
open Spend
variable {tx : Tx} {coin : Coin} {input : TxIn}


private theorem lowOutputCount (bound : j ≤ 2 ^ 17) : word j <<< 32 >>> 32 = word j := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem unchanged {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

/-- Starting at the exhausted input vector, the two mode tests
reach the count call with the receiver and the exact output count. -/
theorem outputCountCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (ctx : r 20 = context) (tx : r 21 = transaction)
    (mode : readLE m (hashFrame + 8) 8 = 1)
    (view : HeaderAt m body) (limits : Spend.TxLimits body)
    (inverse : readLE m coreRV64InverseFiveBase 8 = 0xcccccccccccccccd) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 690, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 1126 ∧
      t.regs 10 = context ∧ t.regs 11 = word body.outputs.val.length ∧
      t.regs 18 = word body.outputs.val.length ∧
      (∀ j, j ∉ [1, 10, 11, 14, 15, 18] → t.regs j = r j) ∧ t.mem = m) := by
  change readLE m (coreRV64SignatureHashBase + (2765898#64 + -388)) 8 = _ at inverse
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [mode, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  rw [mode, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [tx, ctx]
  refine ⟨transactionRead (by decide), transactionRead (by decide), access (by decide), ?_⟩
  rw [inverse, hashOutputCount view limits, Tokenizer.extend_small
    (by have := limits.outputs; omega), lowOutputCount limits.outputs]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

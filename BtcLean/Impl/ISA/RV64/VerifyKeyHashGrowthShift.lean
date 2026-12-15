import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadMove

/-!
  # The first payload cursor in external storage

  The builder selects the large representation by reading its biased
  count. Subtracting the storage bias and the old header width must
  leave an empty suffix before we can use the common move path.

  Checked claims:
  * The shift source follows the copied header and the move has size zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {cap total : Nat} {keep : Word → Prop}

/-- The resumed builder has no old payload to shift. It passes the
fresh buffer just past the header as its source and skips the entire
payload length for the destination. -/
theorem growthShift
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : PayloadRegs r ptr n q) (cursor : q 8 = word width) (old : q 20 = word width)
    (count : readLE m (pushObject + 28) 4 = word (width + 29))
    (base : readLE m pushObject 8 = signatureBuffer) (few : width ≤ 3) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 490, q, m⟩
      (PayloadShift r m ptr (signatureBuffer + word width) n) := by
  rv_window mapped ex
  rw [regs.1.2.1, count]
  refine ⟨access (by decide), ?_⟩
  have biased := Tokenizer.extend_small (by omega : width + 29 < 2 ^ 31)
  have big : (28 : Word).toNat < (word (width + 29)).toNat := by
    rw [show (28 : Word).toNat = 28 from rfl, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [biased, ite_eq_left (by simpa using big)]
  rv_window mapped ex
  rw [regs.1.2.1, base, old, cursor, regs.2.2.2.1]
  refine ⟨access (by decide), ?_⟩
  rv_window mapped ex
  rw [← BitVec.add_assoc (word width) signatureBuffer, BitVec.add_comm (word width) signatureBuffer]
  refine ⟨_, .refl, rfl, rfl, regs.after ?_, rfl, rfl, rfl, ?_, rfl⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl
  interval_cases width <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

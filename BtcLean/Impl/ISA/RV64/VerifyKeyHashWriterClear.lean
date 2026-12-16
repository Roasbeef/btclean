import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyChoice
import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaMemory
import BtcLean.Impl.ISA.Core.ShaExtend

/-!
  # Preparing the RV64 legacy signing receiver

  Core clears a 104-byte HashWriter before invoking the SHA-256
  constructor. The last byte precedes the guard at offset 712.

  Checked claims:
  * All stores stay inside the receiver.
  * The linked call reaches the pinned constructor with the same
    pointer in the receiver and saved registers.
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

/-- The SHA-256 receiver starts 608 bytes above the signature hash stack pointer. -/
def context : Word := hashFrame + 608

/-- The first n doublewords of the receiver are cleared in ascending order. -/
def clear (m : Memory) : Nat → Memory
  | 0 => m
  | n + 1 => store64 (clear m n) (context + word (8 * n)) 0

/-- The thirteen doublewords fill precisely the 104-byte receiver. -/
theorem clear_frame (m : Memory) : Framed m (clear m 13) context 104 := by
  have loop (n : Nat) (fit : n ≤ 13) : Framed m (clear m n) context 104 := by
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      rw [clear]
      apply Framed.write _ (ih (by omega))
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  exact loop 13 le_rfl

/-- Entering the ordinary signing branch clears the receiver and
calls its actual constructor. Only the link and the two copies of
the context pointer change in the register file. -/
theorem constructorCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 166, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256CtorBase ∧ t.regs 1 = coreRV64SignatureHashBase + 228 ∧
      t.regs 10 = context ∧ t.regs 20 = context ∧
      (∀ j, j ∉ [1, 10, 20] → t.regs j = r j) ∧ t.mem = clear m 13) := by
  rv_window mapped ex
  rv_stores mapped ex as cleared with [top]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

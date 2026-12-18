import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Return
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Header

/-!
  # The linked RV64 strict signature check

  Core subtracts the vector pointers before testing the size. The
  subtraction rules out all short and long vectors before the first
  byte load.

  Checked claims:
  * Every size reaches the shared guard check with the independent result.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}

/-- The exact size test selects either an immediate zero result or
the byte checks, with the original pointers and bytes kept intact. -/
theorem inspect (image : Linked m) (top : r 2 = encodingFrame)
    (range : Core.ScriptRange m (r 10) (r 11) xs)
    (readable : Span permissions.readable (r 10) xs.length)
    (apart : DisjointRead frame 32 (r 10) xs.length)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase, r, m⟩
      (Decision r (spills m r) (Der.isValidSignatureEncoding xs)) := by
  have data := input (range.after (fun _ h => (spills_frame m r).byte apart h)) readable
  obtain ⟨mapped, ex⟩ := image
  rv_window mapped ex
  change readLE m (coreRV64IsValidSignatureEncodingBase + 7066354#64) 8 = 0x6028 at cell
  rw [cell, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as current with [top]
  rw [range.distance, rule]
  by_cases outside : xs.length < 9 ∨ 73 < xs.length
  · rw [ite_eq_left (decide_eq_true ((sizeTest range.bound).mpr outside))]
    have fail : (if xs.length < 9 then false
        else if xs.length > 73 then false else headerOk xs) = false := by
      split_ifs <;> first | rfl | omega
    rw [fail]
    exact ⟨_, .refl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  rw [ite_eq_right (by rwa [decide_eq_true_eq, sizeTest range.bound]),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  refine header ⟨current, ex⟩ ?_ data rfl rfl rfl (by omega) (by omega)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

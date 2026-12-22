import RattleVerifyPair

/-!
  # The selected status at the common processor endpoint

  The two interpreter failures report different early errors.
  The later cases preserve the distinction between a false item
  and a true item rejected by the witness check.

  Checked claims:
  * The low four bytes agree with the status for the selected path.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok yes : Bool} {ptr address : Word}
  {hash signature key : List UInt8} {origin target u back out : State}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {size : hash.length = 20} {w : LegacyScratch}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- At the public return the four status bytes hold the code for
the first failed check, or zero when the script succeeds. -/
theorem RetiredPair.status
    (h : RetiredPair encode sig w flags tx i coin hash signature key size
      ptr address origin target u back out ok yes) :
    (readLE out.mem (flagRegisters flags 9) 4).truncate 32 =
      (pairStatus flags hash signature key ok yes).truncate 32 := by
  have path := h.checked.1
  have nz : flagRegisters flags 9 ≠ 0 := by change registers 9 ≠ 0; decide
  rw [PairOutcome] at path
  rw [pairStatus]
  by_cases wrong : Hash160.hash160 key ≠ hash
  · rw [ite_eq_left wrong] at path ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, status, _⟩ := path
    exact status nz
  rw [ite_eq_right wrong] at path ⊢
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false
  · rw [ite_eq_left bad] at path ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, status, _⟩ := path
    exact status nz
  rw [ite_eq_right bad] at path ⊢
  rcases path with ⟨_, rfl, rfl, shape⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, returned⟩
  · exact shape.result.2.2.2.2
  exact returned.result.2.2.2.2

/-- When the flagged rules cannot rescue a failed signature test,
the stored status is zero exactly for an accepted input. -/
theorem RetiredPair.success
    (h : RetiredPair encode sig w flags tx i coin hash signature key size
      ptr address origin target u back out ok yes)
    (reject : ok = false → yes = false) :
    ((pairStatus flags hash signature key ok yes).truncate 32 == 0) = yes := by
  have path := h.checked.1
  rw [PairOutcome] at path
  rw [pairStatus]
  by_cases wrong : Hash160.hash160 key ≠ hash
  · rw [ite_eq_left wrong] at path ⊢
    rw [path.1]
    decide
  rw [ite_eq_right wrong] at path ⊢
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false
  · rw [ite_eq_left bad] at path ⊢
    rw [path.1]
    decide
  rw [ite_eq_right bad]
  cases ok
  · rw [reject rfl]
    decide
  cases yes <;> decide

#assert_axioms RetiredPair.status
#assert_axioms RetiredPair.success

end BtcLean.Impl.ISA.X86.Rattle

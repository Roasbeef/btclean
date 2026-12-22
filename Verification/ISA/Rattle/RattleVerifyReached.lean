import RattleVerifyPair

/-!
  # A processor witness from the reached comparison

  The old return predicate existentially hides the last service
  reply. Reuse its branch and interpreter result, and replay only
  the cleanup needed to keep that reply in the conclusion.

  Checked claims:
  * All four comparison continuations admit the stronger return witness.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok yes : Bool} {ptr address : Word} {m : Memory}
  {hash signature key bytes : List UInt8} {origin target t u out : State}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {size : hash.length = 20} {w : LegacyScratch}
  [supplied : Core.CallerMemory (BitVec 64)]

private theorem comparison_source
    (reach : ReachedComparison flags m bytes hash signature key ptr address origin target u)
    (test : BooleanTest hash signature key (Core.SequencePool.headers 4) ptr address target u t)
    (size : hash.length = 20) : Source hash t.mem := by
  obtain ⟨_, _, _, _, _, _, _, writer⟩ := reach
  obtain ⟨_, _, _, _, sha⟩ := writer
  obtain ⟨_, _, _, _, _, ripemd⟩ := sha
  obtain ⟨_, _, _, _, _, _, _, _, finished⟩ := ripemd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, site, _⟩ := finished
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  exact (handler.loaded size test.reads).1

/-- Starting with the linked comparison and its selected branch,
repeat the same branch's terminal cleanup while retaining the
actual state after the array delete. The resulting witness uses the
same transaction, signature result, witness check and public answer. -/
theorem retire_pair
    (reach : ReachedComparison flags m bytes hash signature key ptr address origin target u)
    (h : PairOutcome encode sig w flags tx i coin hash signature key size
      ptr address origin target u out ok yes) :
    ∃ back final, RetiredPair encode sig w flags tx i coin hash signature key size
      ptr address origin target u back final ok yes := by
  rw [PairOutcome] at h
  by_cases wrong : Hash160.hash160 key ≠ hash
  · rw [ite_eq_left wrong] at h
    obtain ⟨rfl, t, endAt, test, original, rejected, _⟩ := h
    obtain ⟨back, final, retired⟩ :=
      mismatch_exit rejected (comparison_source reach test size) size
    refine ⟨back, final, ?_⟩
    rw [RetiredPair, ite_eq_left wrong]
    exact ⟨rfl, t, endAt, test, original, rejected, retired⟩
  rw [ite_eq_right wrong] at h
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false
  · rw [ite_eq_left bad] at h
    obtain ⟨rfl, endAt, route, caller, _⟩ := h
    obtain ⟨back, final, retired⟩ := encoding_exit route size bad
    refine ⟨back, final, ?_⟩
    rw [RetiredPair, ite_eq_right wrong, ite_eq_left bad]
    exact ⟨rfl, endAt, route, caller, retired⟩
  rw [ite_eq_right bad] at h
  rcases h with ⟨shape, rfl, rfl, t, main, _, result, path, _⟩ |
    ⟨shape, method, t, d, ret, y, k, z, last, digest, trace, result, pc, rsp, al, done, eval,
      main, _, exit, frame, data, path, _⟩
  · obtain ⟨back, final, retired⟩ := empty_exit path result.head result.item.1 result.slots
    refine ⟨back, final, ?_⟩
    rw [RetiredPair, ite_eq_right wrong, ite_eq_right bad]
    exact .inl ⟨shape, rfl, rfl, t, result, retired⟩
  obtain ⟨back, final, retired⟩ := checker_exit frame path
  refine ⟨back, final, ?_⟩
  rw [RetiredPair, ite_eq_right wrong, ite_eq_right bad]
  exact .inr ⟨shape, method, t, d, ret, y, k, z, done, eval, last, digest, trace, result,
    pc, rsp, al, exit, frame, data, retired⟩

#assert_axioms retire_pair

end BtcLean.Impl.ISA.X86.Rattle

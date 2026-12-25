import BtcLean.Impl.ISA.SchnorrRule
import BtcLean.Impl.ISA.TaprootPath
import BtcLean.Script.Taproot.ScriptPath

/-!
  # The commitment rule of a Taproot script path, as btcd checks it

  btcd parses the control block and lifts the internal key first. Then it
  compares the output key and its parity with the tweaked internal key. Script
  has one verdict for all of this.

  Checked claims:
  * A control block with a wrong length or a wrong internal key is not a
    commitment.
  * For a control block of `n` nodes the rule is one equation about the tweaked
    key.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Script.Taproot
open BtcLean.Secp256k1

variable {program control script : List UInt8} {n : Nat}

/-- A commitment has a control block that parses, with an internal key that
lifts to a point. -/
theorem commits_parses (h : verifyScriptPath program control script = true) :
    ∃ cb, ControlBlock.parse control = some cb ∧ Schnorr.keyParses cb.internalKey = true := by
  unfold verifyScriptPath at h
  split_ifs at h
  cases block : ControlBlock.parse control with
  | none => simp [block] at h
  | some cb =>
    refine ⟨cb, rfl, ?_⟩
    simp only [block] at h
    by_contra bad
    have none_ : tweakPubKey cb.internalKey (cb.merkleRoot script) = none := by
      unfold tweakPubKey parseXOnly
      unfold Schnorr.keyParses at bad
      by_cases size : cb.internalKey.length = 32
      · cases lift : liftX (natOfBytes cb.internalKey) with
        | none => simp [size]
        | some P => simp [size, lift] at bad
      · simp [size]
    simp [none_] at h

/-- The rule for a control block with `n` nodes. -/
theorem commits_iff (size : control.length = 33 + 32 * n) (small : n ≤ 128)
    (wide : program.length = 32) :
    verifyScriptPath program control script = true ↔
      tweakPubKey ((control.drop 1).take 32)
        (merkleRootOfPath (tapLeafHash (control.headD 0 &&& 0xfe) script)
          (proofNodes (control.drop 33) n)) =
        some (control.headD 0 &&& 1 == 1, program) := by
  unfold verifyScriptPath ControlBlock.merkleRoot
  rw [ite_eq_left wide, parse_block size small]
  dsimp only
  cases tweakPubKey ((control.drop 1).take 32) (merkleRootOfPath
      (tapLeafHash (control.headD 0 &&& 0xfe) script) (proofNodes (control.drop 33) n)) with
  | none => simp
  | some out =>
    obtain ⟨odd, q⟩ := out
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
    exact and_comm

end BtcLean.Impl.ISA.Taproot

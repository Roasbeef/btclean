import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureWitnessStack

/-!
  # The RV64 Core caller with P2SH and WITNESS enabled

  The caller projects the selected witness to the sole property
  read by this script family, namely whether the vector is empty.
  The same allocation and release service applies in either case.

  Checked claims:
  * Both ordinary and excess entries use the two-flag calling mode.
  * The entries require only a bounded sequence and the selected witness.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SequenceWitness (install cursors flags apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {bytes : List UInt8} {empty : Bool}

variable {tokens : List Script.Token}

/-- The two-flag fixture represents the given locking script and
selected witness emptiness with every runtime service available. -/
theorem entry (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    SequenceEntry permissions live live respond (memory bytes witness.isEmpty) regs
      0 sp low fill 0x5300 bytes tokens flags witness := by
  obtain ⟨separate, seen, held⟩ := range small
  obtain ⟨init, sig⟩ := original (empty := witness.isEmpty) small
  refine ⟨0x6028, 0xc0ffee, 0x10000, 0x10000 + word bytes.length, loaded small, frames,
    environment small, fills, init, rfl, by decide, by decide, by decide,
    sig, locking small, rfl, away (by decide), separate, seen, kept (by decide),
    held, kept (by decide +kernel), kept (by decide +kernel), copy small, suffix small witness,
    tables small, fun _ _ => library small _, ?_⟩
  intro s _ _
  exact ⟨VerifySequencePool.runtime bounded (child sp) s seq limit,
    fun _ _ _ _ _ _ _ _ _ => releases _ _ _ _⟩

/-- The same caller and service supply the protected status slot
and cleanup obligations for the first excess item. -/
theorem entryLimit (seq : Spend.PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    ExcessEntry permissions live live respond (memory bytes witness.isEmpty) regs
      0 sp low fill 0x5300 bytes tokens flags witness := by
  obtain ⟨guard, canary, data, stop, code, space, env, init, wit, stack, link, off, minimal,
    sig, lock, frame, reach, separate, seen, obj, script, reader, max, insert, finish, const,
    lib, _⟩ := entry seq small limit witness
  refine ⟨guard, canary, data, stop, code, space, env, init, wit, stack, link, off, minimal,
    sig, lock, frame, reach, separate, seen, obj, script, reader, max, insert, finish, const,
    lib, fun _ => away (by decide), ?_⟩
  intro s _ _
  exact ⟨VerifySequencePool.excess bounded (child sp) s seq limit,
    fun _ _ _ _ _ _ _ _ => releases _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture.Witness

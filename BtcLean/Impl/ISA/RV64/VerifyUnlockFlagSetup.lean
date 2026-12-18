import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagEntry

/-!
  # Preserved RV64 verifier resources under consensus flags

  A different argument in x13 leaves the allocation sites, static
  table, frame layout and error pointer unchanged.

  Checked claims:
  * The stack and verifier resources suffice for every consensus word.
  * The checked suffix uses both template flags and the actual witness bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

/-- The existing stack copying resources have precisely the same
status pointer and frame under the full consensus word. -/
theorem resources [supplied : Core.CallerMemory (BitVec 64)] (flags : Flags)
    (sig : List UInt8) (small : pk.length ≤ 10000) :
    Zero permissions live live (memory sig pk) 0 sp 0x6028 0xc0ffee (registers flags) := by
  have h := copy (sig := sig) small
  exact ⟨h.subset, h.verifier, h.release, h.frame, h.key, h.reserved, h.copy,
    h.helper, h.alloc, h.inv, h.maximum, h.cell, h.factor⟩

/-- The original low live regions and both linked template tests
remain available for any valid flag combination. The suffix sees
the selected witness emptiness, including a single empty item. -/
theorem suffixInputs (m : Memory) (sig : List UInt8) (w : List (List UInt8))
    (small : pk.length ≤ 10000) (valid : flags.witness → flags.p2sh) :
    Suffix permissions live live (initial m w.isEmpty sig pk) 0 sp low 0x6028
      (registers flags) flags w := by
  let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m w.isEmpty⟩
  have h := suffix (sig := sig) small w
  obtain ⟨_, _, _, clean, bit, flag⟩ := masks flags
  obtain ⟨_, nonnull, vector⟩ := witness m w.isEmpty flags sig small
  exact ⟨h.subset, h.verifier, h.p2sh, h.program, h.release, h.cell, h.length,
    fun zero => (nonnull zero).elim, fun _ => vector, h.key, h.frame, h.slots,
    flag, bit, valid, clean⟩

/-- Both interpreter calls retain the linked verifier, canary,
delete target and status interval for every caller flag word. -/
theorem legacyInputs [supplied : Core.CallerMemory (BitVec 64)] (flags : Flags)
    (sig : List UInt8) (small : pk.length ≤ 10000) :
    Legacy permissions live live (memory sig pk) 0 sp low 0x6028 (registers flags) := by
  have h := legacy (sig := sig) small
  exact ⟨h.subset, h.verifier, h.stub, h.slot, h.helper, h.statics, h.cell,
    h.key, h.length, h.frame, h.status, h.release⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

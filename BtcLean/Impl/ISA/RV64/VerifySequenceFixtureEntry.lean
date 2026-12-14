import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureRelease
import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime

/-!
  # A concrete VerifyScript entry for every supported stack depth

  The same caller and responder serve both branches. Up to 1,000
  pushes Core tests the last payload and destroys the stack. At
  1,001 it skips the test and releases every allocation on the
  error path.

  Checked claims:
  * Both branches have a complete entry from script bounds alone.
  * All reached allocations, copies and deletes have responses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills atDelete)
open Tokenizer (word)

set_option maxRecDepth 16384

variable {bytes : List UInt8} {tokens : List Script.Token}

/-- The caller supplies the original locking bytes, the initialized
frames and every service needed by the ordinary verifier. -/
theorem entry (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    SequenceEntry permissions live live respond (memory bytes) regs 0 sp low fill 0x5300
      bytes tokens .none witness := by
  obtain ⟨apart, seen, held⟩ := range small
  refine ⟨0x6028, 0xc0ffee, 0x10000, 0x10000 + word bytes.length, loaded small, frames,
    environment small, fills, ready small, rfl, by decide, by decide, by decide,
    unlocking small, locking small, rfl, away (by decide), apart, seen, kept (by decide),
    held, kept (by decide +kernel), kept (by decide +kernel), copy small, suffix small witness,
    tables small, fun _ _ => library small _, ?_⟩
  intro s _ _
  exact ⟨VerifySequencePool.runtime bounded (child sp) s seq limit,
    fun _ _ _ _ _ _ _ _ _ => releases _ _ _ _⟩

/-- The same entry protects the status store on the first excess
push and supports destruction of the entire 1,024-slot array. -/
theorem entryLimit (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (limit : tokens.length ≤ 1001) (witness : List (List UInt8)) :
    ExcessEntry permissions live live respond (memory bytes) regs 0 sp low fill 0x5300
      bytes tokens .none witness := by
  obtain ⟨guard, canary, data, stop, code, space, env, init, wit, stack, link, off, minimal,
    sig, lock, frame, reach, apart, seen, obj, script, reader, max, insert, finish, const,
    lib, _⟩ := entry seq small limit witness
  refine ⟨guard, canary, data, stop, code, space, env, init, wit, stack, link, off, minimal,
    sig, lock, frame, reach, apart, seen, obj, script, reader, max, insert, finish, const,
    lib, fun _ => away (by decide), ?_⟩
  intro s _ _
  exact ⟨VerifySequencePool.excess bounded (child sp) s seq limit,
    fun _ _ _ _ _ _ _ _ => releases _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture

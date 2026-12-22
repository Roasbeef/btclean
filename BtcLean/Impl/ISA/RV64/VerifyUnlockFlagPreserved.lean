import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagPair

/-!
  # The RV64 caller after the first interpreter return

  The verifier needs the same checker and witness after evaluating
  scriptSig. Both are outside the frame, allocator and status word.

  Checked claims:
  * The complete transaction projection and checker data survive.
  * The restored witness pointer still describes the selected emptiness bit.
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

open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {array : Word} {capacity : Nat} {items : Items}

/-- Preserving the protected caller ranges keeps the complete
transaction and selected checker in the caller's memory. -/
theorem protectedTransaction
    (keep : ∀ a k, Protected live sp low (registers flags 15) a k →
      readLE t.mem a k = readLE (memory sig pk) a k) :
    Keeps Core.Legacy.region (memory sig pk) t.mem := by
  intro a inside
  unfold Core.Legacy.region at inside
  have bottom : low.toNat = 0x75d0 := by decide
  have safe : Protected live sp low (registers flags 15) a 1 :=
    ⟨VerifySequenceFixture.keptRegion (by omega), away (by omega),
      VerifySequenceFixture.outside (by omega)⟩
  have equal := keep a 1 safe
  rw [readByte, readByte] at equal
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) equal

/-- The checked unlocking call preserves every byte of the
selected checker data and transaction from the initial memory. -/
theorem Unlocked.keeps (h : Unlocked flags sig pk tokens array capacity items t) :
    Keeps Core.Legacy.region (memory sig pk) t.mem :=
  protectedTransaction (flags := flags) h.frame.2.2.2.2.2.2.2

/-- When the verifier restores its witness pointer, the original
cursor comparison follows from the protected caller reads. -/
theorem protectedWitness
    (keep : ∀ a k, Protected live sp low (registers flags 15) a k →
      readLE t.mem a k = readLE (memory sig pk) a k)
    (restore : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12))
    (view : WitnessView permissions (memory sig pk) (selected 0 (registers flags)) empty) :
    WitnessView permissions t.mem (t.regs 18) empty := by
  change t.regs 18 = 0x4900 at restore
  rw [restore]
  change WitnessView permissions (memory sig pk) 0x4900 empty at view
  have safe : Protected live sp low (registers flags 15) 0x4900 16 :=
    ⟨kept (by decide), away (by decide), VerifySequenceFixture.outside (by decide)⟩
  refine ⟨view.1, view.2.1, ?_⟩
  have first : Protected live sp low (registers flags 15) 0x4900 8 :=
    safe.field 0 8 (by decide)
  rw [keep _ _ first, keep _ _ (show Protected live sp low (registers flags 15)
    (0x4900 + 8) 8 from safe.field 8 8 (by decide))]
  exact view.2.2

/-- The original comparison of the two witness cursors still
holds at the first return, at the restored witness pointer. -/
theorem Unlocked.witnessView (h : Unlocked flags sig pk tokens array capacity items t)
    (view : WitnessView permissions (memory sig pk) (selected 0 (registers flags)) empty) :
    WitnessView permissions t.mem (t.regs 18) empty :=
  protectedWitness h.frame.2.2.2.2.2.2.2 h.frame.2.2.2.1 view

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

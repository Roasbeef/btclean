import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCountSource
import BtcLean.Impl.ISA.X86.VerifyUnlockModeFlags

/-!
  # The selected signing controls at the flagged input loop

  The decision saves the selected method, index and digest address.
  The checked writer constructor adds the two remaining controls.
  Keep these words through the version and count writes.

  Checked claims:
  * The constructor uses the same transaction index, method and destination.
  * The count return preserves all six words needed by the serializer.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open Eval.LegacyHash
open private modeCleared from BtcLean.Impl.ISA.X86.VerifyUnlockModeFrame

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start out : State}
  {tx : Tx} {i : Nat} {coin : Coin} {scratch : Memory}
  {first second : Memory}

/-- The constructor call has the exact prologue argument slots and
the two control words written for the supplied method. -/
theorem MethodDecision.inputFlags (h : ModeCtor method d ctor)
    (prior : MethodDecision flags tx i coin hash signature key ptr address method
      origin target u t d) :
    ModeFlags method ctor.mem i := by
  have same (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (mask : DisjointRead (hashSP + 64) 4 a k) (obj : DisjointRead writerContext 104 a k)
      (mode : DisjointRead (hashSP + 40) 4 a k) : readLE ctor.mem a k = readLE d.mem a k := by
    have empty : Scan.Framed (modeLocal d.mem hashSP method)
        (repeatWord (modeLocal d.mem hashSP method) writerContext 13 0) writerContext 104 :=
      modeCleared (modeLocal d.mem hashSP method)
    rw [h.mem]
    exact (link.read_store ..).trans ((mask.read_store ..).trans
      ((empty _ _ obj).trans (mode.read_store ..)))
  obtain ⟨index, _, base, _, _⟩ := prior.choice.slots
  obtain ⟨_, _, _, _, _, dst, method, _⟩ := prior.arguments
  rw [prior.entry.selected.2.1] at index
  refine ⟨?_, h.locals.2.1, ?_, ?_, h.locals.2.2.1, ?_⟩
  all_goals
    rw [same _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
  · exact index
  · exact method
  · exact dst
  exact base

/-- The first write and full CompactSize return leave each input
control unchanged from the checked constructor call. -/
theorem MethodWritten.inputFlags (h : ModeCountWritten method tx i hash signature
      s start out first second)
    (prior : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s) : ModeFlags method out.mem i := by
  apply (prior.decision.inputFlags prior.version.initialized.start).after
  intro a k low count _ high
  have context : DisjointRead writerContext 104 a k := high.storeField 552 104 (by decide)
  have slot : DisjointRead writerLow 8 a k := low.storeField 4144 8 (by decide)
  have link : DisjointRead writerLink 8 a k := low.storeField 4160 8 (by decide)
  have copy : DisjointRead versionCell 4 a k := high.storeField 68 4 (by decide)
  have spill : DisjointRead (scratchAt writerLink) 4096 a k := low.storeField 64 4096 (by decide)
  have firstSlot : DisjointRead (hashSP + 28) 4 a k :=
    by simpa using count.storeField 0 4 (by decide)
  have firstStack : DisjointRead (scratchAt compactLink) 4168 a k :=
    by simpa using low.storeField 0 4168 (by decide)
  rw [h.kept a k firstStack firstSlot context, prior.writer.frame a k spill context,
    prior.version.mem, versionFrame]
  exact (link.read_store ..).trans ((copy.read_store ..).trans (by
    rw [prior.version.initialized.mem, Eval.Hash.initializedRead context slot]))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

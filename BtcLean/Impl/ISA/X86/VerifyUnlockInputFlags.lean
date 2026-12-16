import BtcLean.Impl.ISA.X86.VerifyUnlockInputFrame

/-!
  # The caller's original signing flags at the input loop

  The checked prologue stored the index, result address and method.
  The writer setup added two controls. No subsequent write to the
  receiver, version temporary or input count can reach these words.

  Checked claims:
  * The first CompactSize return retains the original index and method,
    a clear ANYONECANPAY bit, and the selected result pointer.
-/

namespace BtcLean.Impl.ISA.X86

open private cleared from BtcLean.Impl.ISA.X86.VerifyUnlockAllFrame
open Verify.SequencePool.KeyHash (writerContext)

private theorem receiverFrame (m : Btcd.RiscV.Memory) :
    Scan.Framed m (repeatWord m writerContext 13 0) writerContext 104 :=
  cleared m

namespace Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

/-- The argument and mode slots used by the ordinary input and output loops. -/
def InputFlags (m : Memory) (i : Nat) : Prop :=
  (readLE m (hashSP + 24) 4).truncate 32 = (word i).truncate 32 ∧
  (readLE m (hashSP + 40) 4).truncate 32 = 0xffffffff ∧
  (readLE m (hashSP + 44) 4).truncate 32 = 1 ∧
  readLE m (hashSP + 48) 8 = checkerSP + 48 ∧
  readLE m (hashSP + 64) 4 = 0 ∧
  (readLE m (hashSP + 68) 4).truncate 32 = 1

/-- The argument slots are disjoint from all loop temporaries, even
while the count and the scalar pointer at offsets 28 and 32 are set. -/
theorem InputFlags.after (h : InputFlags m i)
    (keep : ∀ a k, DisjointRead (scratchAt compactLink) 4192 a k →
      DisjointRead (hashSP + 28) 12 a k → DisjointRead (hashSP + 56) 8 a k →
      DisjointRead (hashSP + 72) 656 a k → readLE heap a k = readLE m a k) :
    InputFlags heap i := by
  simpa (disch := exact separate (by decide) (by decide) (by decide)) only
    [InputFlags, keep] using h

/-- The constructor call has the exact prologue argument slots and
the two control words written for method one. -/
theorem WriterCtor.inputFlags (h : WriterCtor d ctor)
    (prior : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d) :
    InputFlags ctor.mem i := by
  have same (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (mask : DisjointRead (hashSP + 64) 4 a k) (obj : DisjointRead writerContext 104 a k)
      (mode : DisjointRead (hashSP + 40) 4 a k) : readLE ctor.mem a k = readLE d.mem a k := by
    have empty : Scan.Framed (allLocal d.mem hashSP)
        (repeatWord (allLocal d.mem hashSP) writerContext 13 0) writerContext 104 :=
      receiverFrame (allLocal d.mem hashSP)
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
theorem CountWritten.inputFlags (h : CountWritten tx i hash signature s start out first second)
    (prior : VersionWritten tx i coin hash signature key ptr address array v u t d ctor back call
      scratch s) : InputFlags out.mem i := by
  apply (prior.version.initialized.start.inputFlags prior.decision).after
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

end Verify.SequencePool.KeyHash

end BtcLean.Impl.ISA.X86

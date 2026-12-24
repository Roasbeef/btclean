import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralPush
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCallerFrame

/-!
  # Keeping the verifier arguments across the empty-key prefix

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The actual linked locking invocation retains the original frame and checker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)

variable {flags : Script.Flags} {sig hash signature : List UInt8} {address : Word}
  {m out scratch : Memory} {back call done ripemd fin result ended : State}

/-- The original saves and input fields survive the checked OP_DUP
and OP_HASH160 paths, both hash services and digest publication. -/
theorem ZeroKeyPublished.caller (published : ZeroKeyPublished flags hash signature s
      call result ended)
    (h : ZeroKeyAtHash flags m sig hash signature s t u v)
    (writer : ZeroKeyWriter hash signature v back call)
    (sha : RipemdAt [] call done ripemd)
    (ripe : RipemdFinished [] scratch ripemd fin result) :
    CallerFrame flags s ended.mem := by
  have effects := writer.frame.extend (ripemd := ripemd) (result := result)
    sha.effects ripe.effects
  have writes := h.2.1.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have keep (a n) (span : Span live a n)
      (gap : DisjointRead (scratchAt (sp - 8)) 4104 a n)
      (frame : DisjointRead sp 1856 a n) (obj : DisjointRead (sp + 1984#64) 24 a n)
      (record : DisjointRead (sp + 2304#64) 40 a n) (status : DisjointRead (registers 9) 4 a n) :
      readLE ended.mem a n = readLE s.mem a n := by
    have child : DisjointRead low 136 a n := gap.storeField 3968 136 (by decide)
    have depth := Eval.Numeric.childGap h.1.lock.inputs.copy.depth child
    have away : DisjointRead sp 1848 a n := fun i hi => le_trans (by decide) (frame i hi)
    have dup := h.1.copy.effects a n (StackItems.prior _ (reserved.low span))
      (child.storeField 16 120 (by decide)) (frame.storeField 736 24 (by decide))
      (by rw [h.1.lock.call.2.2.2.2.2.1]; exact obj)
    rw [published.frame _ _ (reserved.low span) (gap.storeField 4096 8 (by decide))
        (frame.storeField 56 8 (by decide)) (obj.storeField 8 8 (by decide)),
      effects _ _ gap (frame.storeField 960 784 (by decide))
        (bufferAway (digestSpaceOnly h.space) span),
      writes.externalRead depth away, dup]
    exact h.1.lock.read h.1.run.entry.2.2.2.2.1 _ _ depth away record status
  obtain ⟨_, _, saved, inputs, witnessAt, header, _⟩ := h.1.lock.args
  refine ⟨h.1.lock.call, published.original.2.2.1.kept, ?_⟩
  simp (disch := first | exact held (by decide) |
    exact separate (by decide) (by decide) (by decide)) only [Verify.Saved, Verify.Inputs, keep]
  exact ⟨saved, inputs, witnessAt, header⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

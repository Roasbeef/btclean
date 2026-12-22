import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashAllocate
import BtcLean.Impl.ISA.X86.VerifyUnlockHashFrame

/-!
  # The saved stack and active items through both hash objects

  The hash methods may write private scratch, their receivers and
  the digest destination. The interpreter's registers and input
  slots belong to this original locking invocation throughout.

  Checked claims:
  * Both the saved selector and independently owned copy survive the digest frame.
  * The active stack and the 23 unread bytes are unchanged.
  * The four locking input slots still name the original caller.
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

open Core.SequencePool (reader)
open StackItems (Items)

variable {flags : Script.Flags} {signature key hash : List UInt8} {r : Nat → Word}
  {m out : Memory} {items : Items}

/-- The selector and saved copy are outside the legal writes of
both hash objects, their private scratch and the output buffer. -/
theorem SavedCopy.digest (h : SavedCopy flags signature key m) (fx : DigestFrame m out)
    (space : StackCopy.DataAllocation (digestKeep reserved items) permissions (reader 20) 20) :
    SavedCopy flags signature key out := by
  refine ⟨?_, ?_, fun bit => (h.2.2 bit).preserve ?_⟩
  · rw [fx]
    · exact h.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · unfold DigestFrame at fx
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, fx]
    exact h.2.1
  intro a k span gap
  exact fx _ _ (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
    (bufferAway space span)

/-- The checker, execution record, script origin and 32-bit flag
spill all precede the first writable hash temporary. -/
theorem digestInputs (fx : DigestFrame m out) (slots : Eval.InputSlots m sp data (r 1) r) :
    Eval.InputSlots out sp data (r 1) r := by
  simp (disch := decide) only [Eval.InputSlots, fx.slot]
  exact slots

/-- The 23 unread locking bytes retain their exact contents. -/
theorem digestSuffix (fx : DigestFrame m out) (size : hash.length = 20)
    (view : ScriptRange m (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))) :
    ScriptRange out (data + 2) (data + 25) (20 :: (hash ++ [136, 172])) := by
  apply view.after
  intro i hi
  have bound : i + 1 ≤ 23 := by simpa [size] using hi
  have same := fx _ _ (DisjointRead.field (base := data + 2) (n := 23)
    (separate (by decide) (by decide) (by decide)) i 1 bound)
    (DisjointRead.field (separate (by decide) (by decide) (by decide)) i 1 bound)
    (DisjointRead.field (separate (by decide) (by decide) (by decide)) i 1 bound)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The hash frame excludes the active headers and payloads.
The fourth unoccupied slot remains reserved for its next user. -/
theorem digestStack (fx : DigestFrame m out)
    (main : MainStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items)
    (space : StackCopy.DataAllocation (digestKeep reserved items) permissions (reader 20) 20) :
    MainStack permissions reserved out sp (Core.SequencePool.headers 4) 4 items := by
  obtain ⟨contents, owned, slots⟩ := main.storage
  refine ⟨main.nonempty, main.fits, ?_, contents.after (StackItems.headersOfReads ?_)
    (owned.protectedReads ?_), owned, slots⟩
  · unfold DigestFrame at fx
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, fx]
    exact main.header
  · intro i k hk
    have fits := hk.trans (Nat.mul_le_mul_left 24 main.fits)
    apply fx
    all_goals
      exact DisjointRead.field (base := Core.SequencePool.headers 4) (n := 96)
        (separate (by decide) (by decide) (by decide)) i k fits
  intro a k item gap
  exact fx _ _ (gap _ _ (reserved.low (held (by decide))))
    (gap _ _ (reserved.low (held (by decide))))
    (space.apart (item.mono fun _ hx => .inl hx))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

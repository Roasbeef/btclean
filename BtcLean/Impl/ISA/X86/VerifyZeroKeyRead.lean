import BtcLean.Impl.ISA.X86.VerifyZeroKeyLock
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDispatch
import BtcLean.Impl.ISA.Core.StackItemsBackedFrame

/-!
  # The saved empty key through the first locking read

  The interpreter and reader write their own frames, the second
  execution record and the status cell. None overlaps either
  stack or the verifier's saved P2SH bit.

  Checked claims:
  * Both stack representations and the unread suffix survive the read.
  * The backup header and its saved selector keep their original values.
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

open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {signature sig pk : List UInt8} {address : Word}
  {m out : Memory}

/-- The verifier's selector and saved stack still correspond to
the same caller flags and two unlocking items. -/
def ZeroKeySaved (flags : Script.Flags) (signature : List UInt8) (m : Memory) : Prop :=
  (readLE m (sp + 1896#64) 4).truncate 32 = (if flags.p2sh then 1 else 0) ∧
  Output.Header m (sp + 2016) (if flags.p2sh then vector else 0)
    (if flags.p2sh then vector + 48 else 0) (if flags.p2sh then vector + 48 else 0) ∧
  (flags.p2sh = true → ZeroKeyStored m signature)

/-- Preserving all reads outside the original low memory protects the two
allocated slots and any signature payload in each. -/
theorem ZeroKeyStored.exterior (h : ZeroKeyStored m signature)
    (keep : ∀ a k, (∀ b j, Span live b j → DisjointRead b j a k) →
      readLE out a k = readLE m a k) : ZeroKeyStored out signature := by
  obtain ⟨contents, own, slots⟩ := h
  refine ⟨contents.after (StackItems.headersOfReads ?_) (own.protectedReads ?_), own, slots⟩
  · intro i k hi
    exact keep _ _ fun _ _ span =>
      (slots.apart (StackItems.prior _ (initial span))).flip.field i k hi
  exact fun _ _ _ gap => keep _ _ fun _ _ span => gap _ _ (initial span)

/-- The only nonlocal writes before OP_DUP touch the second
execution record and the status pointer. -/
theorem ZeroKeyLock.read (h : ZeroKeyLock flags signature pk m s)
    (after : Eval.AfterRead s.regs s.mem out sp (registers 9))
    (a : Word) (k : Nat) (lo : DisjointRead (sp - 96) 96 a k)
    (hi : DisjointRead sp 1848 a k) (record : DisjointRead (sp + 2304#64) 40 a k)
    (err : DisjointRead (registers 9) 4 a k) : readLE out a k = readLE s.mem a k := by
  rw [after _ _ lo hi, h.call.2.2.2.2.2.2.2.2.2.2.1]
  exact Eval.pending_read _ ⟨record.storeField 36 4 (by decide),
    record.storeField 33 1 (by decide), fun _ => err⟩

/-- The reached locking interpreter preserves both stacks
and the entire program through its first opcode read. -/
theorem ZeroKeyLock.afterRead (h : ZeroKeyLock flags signature pk m s)
    (after : Eval.AfterRead s.regs s.mem out sp (registers 9)) :
    ItemStack permissions live out sp (Core.SequencePool.headers 2) 2
        (zeroKeyItems signature) ∧
      ZeroKeySaved flags signature out ∧ ScriptRange out data (data + word pk.length) pk := by
  have exterior : ∀ a k, (∀ b j, Span live b j → DisjointRead b j a k) →
      readLE out a k = readLE s.mem a k := by
    intro a k gap
    apply h.read after <;> exact gap _ _ (held (by decide))
  refine ⟨h.main.after ?_ exterior, ⟨?_, ?_, fun bit => (h.stored bit).exterior exterior⟩,
    h.program.view.after ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, h.read after]
    exact h.main.header
  · rw [h.read after]
    · exact h.bit
    all_goals exact separate (by decide) (by decide) (by decide)
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [Output.Header, h.read after]
    exact h.backup
  intro i hi
  have eq := Eval.Numeric.fieldAfterRead after
    (Eval.Numeric.childGap h.inputs.copy.depth h.inputs.script.2.1) h.program.script i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

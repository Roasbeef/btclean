import BtcLean.Impl.ISA.X86.VerifyNullLock
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDispatch
import BtcLean.Impl.ISA.Core.StackItemsBackedFrame

/-!
  # The saved null slot through the first locking read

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

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {signature key sig pk : List UInt8} {address : Word}
  {m out : Memory}

/-- The ordinary pool owns the first key at index one after the null signature. -/
abbrev keySlot : Word := Core.SequencePool.payload 1

/-- The verifier's selector and saved stack still correspond to
the same caller flags and two unlocking items. -/
def NullSaved (flags : Script.Flags) (key : List UInt8) (m : Memory) : Prop :=
  (readLE m (sp + 1896#64) 4).truncate 32 = (if flags.p2sh then 1 else 0) ∧
  Output.Header m (sp + 2016) (if flags.p2sh then vector else 0)
    (if flags.p2sh then vector + 48 else 0) (if flags.p2sh then vector + 48 else 0) ∧
  (flags.p2sh = true → NullStored m key)

/-- Preserving all reads outside the original low memory protects
the two allocated slots and both independently owned payloads. -/
theorem NullStored.exterior (h : NullStored m key)
    (keep : ∀ a k, (∀ b j, Span live b j → DisjointRead b j a k) →
      readLE out a k = readLE m a k) : NullStored out key := by
  obtain ⟨contents, own, slots⟩ := h
  refine ⟨contents.after (StackItems.headersOfReads ?_) (own.protectedReads ?_), own, slots⟩
  · intro i k hi
    exact keep _ _ fun _ _ span =>
      (slots.apart (StackItems.prior _ (initial span))).flip.field i k hi
  exact fun _ _ _ gap => keep _ _ fun _ _ span => gap _ _ (initial span)

/-- The only nonlocal writes before OP_DUP touch the second
execution record and the status pointer. -/
theorem NullLock.read (h : NullLock flags key pk m s)
    (after : Eval.AfterRead s.regs s.mem out sp (registers 9))
    (a : Word) (k : Nat) (lo : DisjointRead (sp - 96) 96 a k)
    (hi : DisjointRead sp 1848 a k) (record : DisjointRead (sp + 2304#64) 40 a k)
    (err : DisjointRead (registers 9) 4 a k) : readLE out a k = readLE s.mem a k := by
  rw [after _ _ lo hi, h.call.2.2.2.2.2.2.2.2.2.2.1]
  exact Eval.pending_read _ ⟨record.storeField 36 4 (by decide),
    record.storeField 33 1 (by decide), fun _ => err⟩

/-- The reached locking interpreter preserves both stacks
and the entire program through its first opcode read. -/
theorem NullLock.afterRead (h : NullLock flags key pk m s)
    (after : Eval.AfterRead s.regs s.mem out sp (registers 9)) :
    ItemStack permissions live out sp (Core.SequencePool.headers 2) 2
        [(0, []), (keySlot, key)] ∧
      NullSaved flags key out ∧ ScriptRange out data (data + word pk.length) pk := by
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

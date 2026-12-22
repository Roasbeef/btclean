import BtcLean.Impl.ISA.X86.VerifyNullMethodCall
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerBounds

/-!
  # The allocated key alongside an empty signature on x86-64

  Checked claims:
  * The checker reads two distinct bounds for the actual nonempty second item.
  * Neither slot changes while the guard and register saves are installed.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The prologue saves its six registers and reads the key bounds
from the allocated second slot, preserving the argument registers. -/
theorem NullMethod.load
    (h : NullMethod flags hash key array last out result entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, AtKeyByte keySlot array key entry t := by
  have call := h.call
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  have code := h.mapped.2.2.2
  obtain ⟨_, z, path, pc, tls, mem, top, bp, sig, obj, arg, script, ver⟩ :=
    Eval.Checker.save (sp := checkerSP) (f := entry.flags) (fs := entry.fsBase)
      code ex call.frame.1 (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.pc] at path
  have trace : CheckedTrace permissions entry z := path
  have seg := tls.trans call.frame.2.1
  have stack := h.stack
  have gap : DisjointRead checkerSP 216 array 96 := stack.apart (held (by decide))
  have access : UserSpan permissions.readable array 96 := stack.storage.2.2.1.2.1
  have keyData : Core.Output.Holds entry.mem (array + 24) keySlot
      (keySlot + word key.length) key := stack.storage.1 1 (by simp)
  have after : Scan.Framed entry.mem z.mem checkerSP 216 := mem.symm ▸ checkerFrame entry
  have beginKey : readLE z.mem (array + 24) 8 = keySlot :=
    (after _ _ (gap.field 24 8 (by decide))).trans keyData.1.1
  have away := (gap.field 24 16 (by decide)).field 8 8 (by decide)
  have endKey : readLE z.mem (array + 24 + 8) 8 = keySlot + word key.length :=
    (after _ _ away).trans keyData.1.2.1
  have nonempty : readLE z.mem (array + 24) 8 ≠ readLE z.mem (array + 24 + 8) 8 := by
    rw [beginKey, endKey]
    intro eq
    have ne : word key.length = 0 := by
      simpa [BitVec.add_comm] using congrArg (fun a => a - keySlot) eq.symm
    have hi := congrArg BitVec.toNat ne
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hi
    exact (Nat.ne_of_gt pos) hi
  obtain ⟨_, t, steps, next, fs, saved, first, last, bp', top', sig', obj', script', ver'⟩ :=
    Eval.Checker.bounds (f := z.flags) (fs := z.fsBase) (Eval.preserve trace code ex)
      ex bp (arg.trans call.args.2.2.1) (access.field 24 16 (by decide))
      nonempty (away.storeField 152 8 (by decide))
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at steps
  refine ⟨t, trace.trans steps, next, ?_, ⟨first.trans beginKey, last.trans endKey⟩,
    ⟨bp', top'.trans top, fs.trans seg⟩, sig'.trans (sig.trans call.args.2.1),
    obj'.trans (obj.trans call.args.1), script'.trans (script.trans call.args.2.2.2.1),
    ver'.trans (ver.trans call.args.2.2.2.2)⟩
  rw [saved, seg, after _ _ (separate (by decide) (by decide) (by decide)), mem]
  rfl

/-- The checked prologue touches only its guard and six saved words.
It retains both the zero bounds and the original allocated key. -/
theorem NullMethod.retained (h : NullMethod flags hash key array last out result entry) :
    ItemStack permissions live (checkerSaves entry) sp array 4 [(0, []), (keySlot, key)] := by
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact checkerGuardFrame entry _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead checkerSP 216 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact checkerGuardFrame entry _ _ (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

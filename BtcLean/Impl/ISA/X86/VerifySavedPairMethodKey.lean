import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCall
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerShape

/-!
  # The checked method reads the original public key

  The checker loads the two endpoints of the public-key vector.
  Its length is positive and at most 520 bytes, so it reads the
  actual tag in the first payload byte before the shape decision.

  Checked claims:
  * The original key bytes select the copy or failure block.
  * The caller data survives the register and TLS saves.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

/-- The virtual method reads both key bounds and retains the
original argument registers in the measured prologue. -/
theorem AtMethod.load
    (h : AtMethod flags hash signature key ptr address array result entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, AtKeyByte address array key entry t := by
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
  have stack := h.memory.stack
  have gap : DisjointRead checkerSP 216 array 96 := stack.apart (held (by decide))
  have access : UserSpan permissions.readable array 96 := stack.storage.2.2.1.2.1
  have keyData : Core.Output.Holds entry.mem (array + 24) address
      (address + word key.length) key := stack.storage.1 1 (by simp)
  have after : Scan.Framed entry.mem z.mem checkerSP 216 := mem.symm ▸ checkerFrame entry
  have beginKey : readLE z.mem (array + 24) 8 = address :=
    (after _ _ (gap.field 24 8 (by decide))).trans keyData.1.1
  have away := (gap.field 24 16 (by decide)).field 8 8 (by decide)
  have endKey : readLE z.mem (array + 24 + 8) 8 = address + word key.length :=
    (after _ _ away).trans keyData.1.2.1
  have nonempty : readLE z.mem (array + 24) 8 ≠ readLE z.mem (array + 24 + 8) 8 := by
    rw [beginKey, endKey]
    intro eq
    have ne : word key.length = 0 := by
      simpa [BitVec.add_comm] using congrArg (fun a => a - address) eq.symm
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

/-- The shape test on the supplied key reaches the copy at +122
or the failure at +91 with the same script and owned inputs. -/
theorem AtMethod.test
    (h : AtMethod flags hash signature key ptr address array result entry)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, KeyChecked hash signature key ptr address array entry t := by
  rcases key with _ | ⟨tag, rest⟩
  · simp at pos
  obtain ⟨z, loaded⟩ := h.load pos limit
  have current := h.memory.retain (checkerGuardFrame entry) size bound
  rw [← loaded.mem] at current
  have slot : Core.Output.Holds z.mem (array + 24) address
      (address + word (tag :: rest).length) (tag :: rest) := current.stack.storage.1 1 (by simp)
  have val : z.mem (z.regs 6) = tag.toBitVec := by
    rw [loaded.bounds.1]
    simpa [word] using slot.2 0 pos
  have access : UserSpan permissions.readable address (tag :: rest).length :=
    (current.stack.storage.2.1.fresh (ptr := address) (bytes := tag :: rest) (by simp)).1.2.1
  have byte : UserSpan permissions.readable (z.regs 6) 1 := by
    rw [loaded.bounds.1]
    simpa using access.field 0 1 pos
  have diff : z.regs 0 - z.regs 6 = word (tag :: rest).length := by
    rw [loaded.bounds.2, loaded.bounds.1, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨_, t, path, pc, tls, mem, bp, rsp, src, sig, obj, code, ver, count⟩ :=
    Eval.Checker.shape (fs := z.fsBase) (f := z.flags) (current.source.checker size).2.2.2
      (executable (by decide) (by decide +kernel)) tag val byte loaded.args.2.2.2 diff pos limit
  rw [← loaded.pc] at path
  refine ⟨t, ⟨z, loaded, path⟩, mem.trans loaded.mem, ⟨bp.trans loaded.frame.1,
    rsp.trans loaded.frame.2.1, tls.trans loaded.frame.2.2⟩, ⟨src.trans loaded.bounds.1,
    sig.trans loaded.args.1, obj.trans loaded.args.2.1, code.trans loaded.args.2.2.1, ver⟩,
    mem.symm ▸ current, ?_, ?_⟩
  · intro bad
    rw [Spend.HasKeyShape] at bad
    rw [pc, ite_eq_right bad]
  · intro good
    rw [Spend.HasKeyShape] at good
    exact ⟨by rw [pc, ite_eq_left good], count good⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

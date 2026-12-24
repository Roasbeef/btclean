import BtcLean.Impl.ISA.X86.VerifyItemMethodCall
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodKey
import BtcLean.Impl.ISA.X86.EvalCheckerEmptyKey

/-!
  # An empty public key in the virtual checker

  The second slot has a null pointer and equal bounds. The checker
  leaves for its false block before the signature is read.

  Checked claims:
  * The prologue saves the caller and loads both equal pointers.
  * The scriptCode, the signature and the result byte are unchanged.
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

/-- The checker's own frame after the key bounds select failure. -/
structure ItemKeyMissing (hash signature : List UInt8) (ptr address array : Word)
    (entry t : State) : Prop where
  /-- The path includes the prologue and both pointer reads. -/
  path : CheckedTrace permissions entry t
  /-- The false block follows the pointer comparison. -/
  pc : t.pc = coreAMD64CheckECDSASignatureBase + 91
  /-- Only the six register saves and the guard have changed. -/
  mem : t.mem = checkerSaves entry
  /-- The saved frame is ready for the common epilogue. -/
  frame : t.regs 5 = checkerSP + 208 ∧ t.regs 4 = checkerSP ∧ t.fsBase = 0x6000
  /-- The caller's script, slots and mode survive. -/
  memory : ItemCheckerData hash signature [] array ptr address t.mem

/-- The empty key takes this branch for every signature. -/
theorem ItemAtMethod.missing
    (h : ItemAtMethod flags hash signature [] ptr address array result entry)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ t, ItemKeyMissing hash signature ptr address array entry t := by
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
      (address + word 0) [] := stack.storage.1 1 (by simp)
  have after : Scan.Framed entry.mem z.mem checkerSP 216 := mem.symm ▸ checkerFrame entry
  have away := (gap.field 24 16 (by decide)).field 8 8 (by decide)
  have same : readLE z.mem (array + 24) 8 = readLE z.mem (array + 24 + 8) 8 := by
    have start : readLE z.mem (array + 24) 8 = address :=
      (after _ _ (gap.field 24 8 (by decide))).trans keyData.1.1
    have stop : readLE z.mem (array + 24 + 8) 8 = address + word 0 :=
      (after _ _ away).trans keyData.1.2.1
    rw [start, stop]
    exact (BitVec.add_zero _).symm
  obtain ⟨_, t, steps, next, fs, saved, bp', top'⟩ :=
    Eval.Checker.emptyBounds (f := z.flags) (fs := z.fsBase) (Eval.preserve trace code ex)
      ex bp (arg.trans call.args.2.2.1) (access.field 24 16 (by decide))
      same (away.storeField 152 8 (by decide))
      (by rw [seg]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [← pc] at steps
  have stored : t.mem = checkerSaves entry := by
    rw [saved, seg, after _ _ (separate (by decide) (by decide) (by decide)), mem]
    rfl
  exact ⟨t, trace.trans steps, next, stored, ⟨bp', top'.trans top, fs.trans seg⟩,
    by rw [stored]; exact h.memory.retain (checkerGuardFrame entry) size bound⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

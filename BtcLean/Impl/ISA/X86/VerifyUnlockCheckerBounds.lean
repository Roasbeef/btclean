import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerSpills

/-!
  # Bound the key from the second occupied vector

  The original key vector survives the six pushes in the second
  position. Its measured start and end are distinct even for a
  one-byte key, so the checker must reach the tag load.

  Checked claims:
  * The checked method saves its caller and takes the nonempty arm.
  * RSI and RAX point to the start and end of the actual key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

/-- The active state before the first key-byte load retains the frame,
the signature and checker arguments, and both key endpoints. -/
structure AtKeyByte (address array : Word) (key : List UInt8) (entry t : State) : Prop where
  /-- The prologue and both loads are checked. -/
  path : CheckedTrace permissions entry t
  /-- The instruction at +54 reads the first key byte. -/
  pc : t.pc = coreAMD64CheckECDSASignatureBase + 54
  /-- Only the six registers and a copy of the TLS guard were stored. -/
  mem : t.mem = checkerSaves entry
  /-- Both vector endpoints are loaded from the second stack item. -/
  bounds : t.regs 6 = address ∧ t.regs 0 = address + word key.length
  /-- The new frame and the original TLS pointer are in place. -/
  frame : t.regs 5 = checkerSP + 208 ∧ t.regs 4 = checkerSP ∧ t.fsBase = 0x6000
  /-- The signature, receiver, script and base version remain accessible. -/
  args : t.regs 12 = array ∧ t.regs 7 = 0x4800 ∧ t.regs 1 = scriptCode ∧ t.regs 8 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual pushes, guard store and vector loads put the original
public key bounds in RSI and RAX at +54. -/
theorem AtChecker.load
    (h : AtChecker hash signature key ptr address array v u entry)
    (pos : 0 < key.length) (limit : key.length ≤ 520) :
    ∃ t, AtKeyByte address array key entry t := by
  obtain ⟨_, _, call⟩ := h.path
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

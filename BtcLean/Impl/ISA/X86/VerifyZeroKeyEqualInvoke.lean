import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualLoop
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualRead

/-!
  # Invoking the OP_EQUALVERIFY reader

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The next read sees opcode 136 at the expected locking-script offset.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader call receives the original lock script's two-byte
suffix and the entire existing vector. -/
theorem ZeroKeyEqualLoop.invoke (h : ZeroKeyEqualLoop hash array items checked next)
    (size : hash.length = 20) :
    CheckedArrives permissions next (fun start =>
      SecondCall coreAMD64EvalScriptBase sp 0x6000 (data + 23) (data + 25)
        (reader 20) 20 [136, 172] next start) := by
  have path := h.path
  have frame := path.frame
  obtain ⟨last, rd, _⟩ := frame.source.inputs (off := 23) (n := 2) size (by decide) (by decide)
  have code := region_mapped frame.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have run := Eval.Reader.enterWith (f := next.flags) (op := 136) (tail := [172]) code
    (readable (by decide)) path.regs.1 path.regs.2.1 frame.refs
    (by rw [path.regs.2.2]; exact last) (by rw [path.regs.2.2]; exact readable (by decide))
    (by rw [path.regs.2.2]; exact readable (by decide)) ex rd h.rest path.iter h.header
  obtain ⟨valid, regs, flags, trace, child, stop, it, dst, vec, saved, script, area,
      entry, link, clear, hdr, writes⟩ := run
  rw [← path.pc, ← path.tls] at trace
  exact ⟨by rw [path.pc]; exact valid, _, trace, ⟨rfl, child, it, stop, dst, vec,
    rfl, path.tls, saved.trans path.regs.2.1.symm, script⟩, area, entry, link, clear, hdr, writes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

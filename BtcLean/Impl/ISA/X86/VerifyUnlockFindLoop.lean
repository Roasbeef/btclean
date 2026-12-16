import BtcLean.Impl.ISA.X86.VerifyUnlockFindLocals

/-!
  # From physical pattern count to the first copy iteration

  A zero count could skip the whole routine. The actual
  encoding has at least the push header and therefore reaches
  the inline result initialization on both storage paths.

  Checked claims:
  * The reached helper clears its output and computes both input bounds.
  * Its first iteration has an empty retained prefix and zero deletions.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the direct copy loop the two pointers delimit the next input
fragment, and ESI contains the length of the retained output. -/
structure FindLoop (hash signature : List UInt8) (buffer : Word) (r : Nat → Word)
    (fromByte cursor : Word) (bytes : List UInt8) (deleted : Nat) (s : State) : Prop where
  /-- The next instruction loads the advanced input cursor. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 149
  /-- The stack pointer, TLS base and forward direction survive. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- RBX is the start of the next input fragment. -/
  start : s.regs 3 = fromByte
  /-- ESI holds the current inline size. -/
  size : s.regs 6 = word bytes.length
  /-- R13 counts completed removals. -/
  removed : s.regs 13 = word deleted
  /-- R14 points to the encoded pattern. -/
  pattern : s.regs 14 = pushObject
  /-- R15 is the end of the 25-byte locking script. -/
  stop : s.regs 15 = scriptCode + 25
  /-- Both actual input scripts and the loaded code are still available. -/
  inputs : FindObjects hash signature buffer s.mem
  /-- All incoming saves and the original link are still available. -/
  saved : FindSaved r s.mem
  /-- Both sizes, the cursor and the result describe this iteration. -/
  locals : FindLocals s.mem cursor bytes

/-- At the first copy the interval is empty and the deletion count
and output size are both zero, even for an external pattern. -/
theorem FindMeasured.scan
    (h : FindMeasured (Script.pushEncoding signature).length last first after)
    (input : FindObjects hash signature buffer after.mem)
    (saved : FindSaved last.regs after.mem) (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions after t ∧ FindReads after.mem t.mem ∧
      FindLoop hash signature buffer last.regs scriptCode scriptCode [] 0 t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := input.source.findCode size
  have write : UserSpan permissions.writable findSP 184 := writable (by decide) (by decide)
  obtain ⟨_, a, p, apc, afs, am, _, rsp, r7, r6⟩ :=
    Eval.Deletion.nonempty (fs := after.fsBase)
      (h := physicalCount (Script.pushEncoding signature).length) code ex
      input.size.1 input.size.2 rfl h.raw h.sub
  rw [← h.pc, ← h.flags] at p
  change CheckedTrace permissions after a at p
  obtain ⟨_, b, q, bpc, bfs, bm, top, start, push, stop⟩ :=
    Eval.Deletion.clear (f := a.flags) (fs := a.fsBase) (Eval.preserve p code ex) ex
      (rsp.trans h.frame.1) (r7.trans h.args.1) write (by decide) (by decide)
      (am.symm ▸ input.length) (readable (by decide))
  rw [← apc] at q
  change CheckedTrace permissions a b at q
  obtain ⟨_, t, z, pc, fs, mem, sp', first', count, gone, arg, end'⟩ :=
    Eval.Deletion.loopEntry (f := b.flags) (fs := b.fsBase)
      (Eval.preserve (p.trans q) code ex) ex top start write (readable (by decide))
  rw [← bpc] at z
  change CheckedTrace permissions b t at z
  rw [bm, am] at mem
  have path := (p.trans q).trans z
  have keep : FindReads after.mem t.mem := mem.symm ▸ FindReads.start after.mem
  exact ⟨t, path, keep, pc, ⟨sp', fs.trans (bfs.trans (afs.trans h.frame.2)),
    (CheckedTrace.direction (h.trace.trans path)).trans h.call.direction⟩, first', count, gone,
    arg.trans (push.trans (r6.trans h.args.2)), end'.trans stop, keep.inputs input size,
    keep.saved saved, mem.symm ▸ FindLocals.start after.mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

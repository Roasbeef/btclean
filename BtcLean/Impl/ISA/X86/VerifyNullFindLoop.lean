import BtcLean.Impl.ISA.X86.VerifyNullFindObjects

/-!
  # The first x86-64 scan interval for OP_0

  Checked claims:
  * The checked entry reads the actual direct length and starts with zero deletions.
  * The locking script and inline pattern remain available.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- At the direct copy loop the two pointers delimit the next input
fragment, and ESI contains the length of the retained output. -/
structure NullFindLoop (hash : List UInt8) (r : Nat → Word)
    (fromByte cursor : Word) (bytes : List UInt8) (s : State) : Prop where
  /-- The next instruction loads the advanced input cursor. -/
  pc : s.pc = coreAMD64FindAndDeleteBase + 149
  /-- The stack pointer, TLS base and forward direction survive. -/
  frame : s.regs 4 = findSP ∧ s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- RBX is the start of the next input fragment. -/
  start : s.regs 3 = fromByte
  /-- ESI holds the current inline size. -/
  size : s.regs 6 = word bytes.length
  /-- R13 counts completed removals. -/
  removed : s.regs 13 = word 0
  /-- R14 points to the encoded pattern. -/
  pattern : s.regs 14 = pushObject
  /-- R15 is the end of the 25-byte locking script. -/
  stop : s.regs 15 = scriptCode + 25
  /-- Both actual input scripts and the loaded code are still available. -/
  inputs : NullFindObjects hash s.mem
  /-- All incoming saves and the original link are still available. -/
  saved : FindSaved r s.mem
  /-- Both sizes, the cursor and the result describe this iteration. -/
  locals : FindLocals s.mem cursor bytes

/-- At the first copy the interval is empty and the deletion count
and output size are both zero, for the one-byte pattern. -/
theorem NullFindObjects.scan
    (h : FindMeasured 1 last first after)
    (input : NullFindObjects hash after.mem)
    (saved : FindSaved last.regs after.mem) (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions after t ∧ FindReads after.mem t.mem ∧
      NullFindLoop hash last.regs scriptCode scriptCode [] t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := input.source.findCode size
  have write : UserSpan permissions.writable findSP 184 := writable (by decide) (by decide)
  obtain ⟨_, a, p, apc, afs, am, _, rsp, r7, r6⟩ :=
    Eval.Deletion.nonempty (fs := after.fsBase)
      (n := 1) (h := physicalCount 1) code ex
      (by decide) (by decide) rfl h.raw h.sub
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
    arg.trans (push.trans (r6.trans h.args.2)), end'.trans stop, input.afterReads keep size,
    keep.saved saved, mem.symm ▸ FindLocals.start after.mem⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

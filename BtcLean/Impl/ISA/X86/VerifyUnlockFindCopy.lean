import BtcLean.Impl.ISA.X86.VerifyUnlockFindAppend

/-!
  # The path from the move response to the pattern test

  First restore the linked image across the empty move. The
  size update, indexed prefix and optional spill refresh then
  share a single execution witness.

  Checked claims:
  * Both input bounds lie inside the 25-byte script and the result fits inline.
  * The copied bytes and retained scan registers hold together at +265.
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

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Under the checked loop bounds both copy cases reach the pattern
test with the new prefix and the original deletion state. -/
theorem FindShift.copy {i : Nat}
    (moved : FindShift (scriptCode + word i) h n s stub back)
    (input : FindObjects hash signature buffer s.mem)
    (size : hash.length = 20) (count : readLE s.mem (findSP + 108) 4 = word h)
    (room : h + n ≤ 25) (within : i + n ≤ 25) :
    ∃ t, CheckedTrace permissions back t ∧
      t.pc = coreAMD64FindAndDeleteBase + 265 ∧ t.fsBase = 0x6000 ∧ t.regs 4 = findSP ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15 ∧
      FindRetained back (scriptCode + word i) h n t.mem := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := Eval.preserve moved.path (input.source.findCode size) ex
  rw [← moved.shift.mem] at code
  obtain ⟨_, a, step, pc, fs, mem, top, src, stop, d, p, e⟩ :=
    retainCount (fs := back.fsBase) (f := back.flags) code ex moved.stack.1 moved.input.2.2
      room ((moved.frame _ _ (separate (by decide) (by decide) (by decide))).trans count)
      (readable (by decide)) (writable (by decide) (by decide))
  rw [← moved.pc] at step
  change CheckedTrace permissions back a at step
  have read : UserSpan permissions.readable scriptCode 25 := readable (by decide)
  have write : UserSpan permissions.writable (findSP + 80) 28 := writable (by decide) (by decide)
  have gap : DisjointRead (findSP + 80) 28 scriptCode 25 :=
    separate (by decide) (by decide) (by decide)
  obtain ⟨_, b, steps, end', guard, stack, gone, pat, last, copied⟩ :=
    retainRange (fs := a.fsBase) (f := a.flags) (Eval.preserve step code ex) ex top
      (src.trans moved.input.1) (stop.trans moved.input.2.1)
      (mem.symm ▸ (moved.counts room).1) (readable (by decide)) (by omega)
      (read.field i n within) (write.field h n (by omega))
      ((gap.field i n within).storeField h n (by omega))
  rw [← pc] at steps
  rw [mem] at copied
  change FindRetained back (scriptCode + word i) h n b.mem at copied
  obtain ⟨spill, stored⟩ := moved.sizes copied room
  have route : CheckedTrace permissions back b := step.trans steps
  obtain ⟨_, t, tail, next, tls, same, rsp, n13, n14, n15⟩ :=
    retainRefresh (n := n) (fs := b.fsBase) (f := b.flags) (Eval.preserve route code ex)
      ex stack stored spill room (readable (by decide)) (writable (by decide) (by decide))
  rw [← end'] at tail
  exact ⟨t, route.trans tail, next, tls.trans (guard.trans (fs.trans moved.stack.2)),
    rsp, n13.trans (gone.trans (d.trans moved.kept.1)),
    n14.trans (pat.trans (p.trans moved.kept.2.1)),
    n15.trans (last.trans (e.trans moved.kept.2.2)), same.symm ▸ copied⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

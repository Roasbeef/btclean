import BtcLean.Impl.ISA.X86.VerifyNullFindLoop

/-!
  # Copying a retained interval of the original locking program

  Checked claims:
  * The scan passes the actual interval to the linked copy operation.
  * The checked return preserves its source and updates only the local result.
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

/-- The measured interval and both current pointers supply the actual
stub arguments. Returning from that service changes no bytes. -/
theorem NullFindLoop.shift (loop : NullFindLoop hash r data (data + word n)
    bytes s) (size : hash.length = 20) (room : bytes.length + n ≤ 25) :
    ∃ stub back, FindShift data bytes.length n s stub back := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := loop.inputs.source.findCode size
  obtain ⟨_, a, first, next, fs, mem, top, src, width, len, stop, gone, pat, hi⟩ :=
    retainSize (fs := s.fsBase) (f := s.flags) code ex loop.frame.1 loop.start loop.size
      (readable (by decide)) loop.locals.input room
  rw [← loop.pc] at first
  change CheckedTrace permissions s a at first
  obtain ⟨_, stub, steps, pc, tls, saved, rsp, dst, old, count, held⟩ :=
    retainMove (fs := a.fsBase) (f := a.flags) (Eval.preserve first code ex) ex top len room
      (mem.symm ▸ loop.locals.spill) (mem.symm ▸ loop.locals.storage) (readable (by decide))
      (writable (by decide) (by decide)) (writable (by decide) (by decide))
  rw [← next] at steps
  rw [mem] at saved
  have path : CheckedTrace permissions s stub := first.trans steps
  have supply : Supply s.mem (issued s.mem) := ⟨rfl, loop.inputs.source.memmove size⟩
  have live : UserSpan permissions.readable (findSP + 80) 28 := readable (by decide)
  have fit : UserSpan permissions.writable (findSP + 80) 28 := writable (by decide) (by decide)
  obtain ⟨back, shift⟩ := BuilderShift.ofResolved (link := coreAMD64FindAndDeleteBase + 209)
    (supply.path path).2 (path.direction.trans loop.frame.2.2)
    pc rsp (by decide) (readable (by decide)) (by rw [saved, Scan.read_eight])
    (by decide) old dst (live.field bytes.length 1 (by omega))
    (by rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact fit.field _ 1 (by omega)) count
  obtain ⟨link, stack, guard, ok⟩ := shift.resumed
  have keep (i : Nat) (inside : i ∈ [3, 5, 12, 13, 14, 15]) :=
    (ok i inside).trans (held i inside)
  refine ⟨stub, back, path, shift, ?_, link,
    ⟨stack, guard.trans (tls.trans (fs.trans loop.frame.2.1))⟩, ?_,
    ⟨(keep 3 (by decide)).trans src, (keep 12 (by decide)).trans stop,
      (keep 5 (by decide)).trans width⟩,
    (keep 13 (by decide)).trans gone, (keep 14 (by decide)).trans pat,
    (keep 15 (by decide)).trans hi⟩
  · rw [shift.mem, saved]
    intro a k gap
    erw [(gap.storeField 0 8 (by decide)).read_store,
      (gap.storeField 8 8 (by decide)).read_store]
  rw [shift.mem, saved, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    Scan.read_eight]

/-- Under the checked loop bounds both copy cases reach the pattern
test with the new prefix and the original deletion state. -/
theorem copyNullInterval {i : Nat}
    (moved : FindShift (scriptCode + word i) h n s stub back)
    (input : NullFindObjects hash s.mem)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

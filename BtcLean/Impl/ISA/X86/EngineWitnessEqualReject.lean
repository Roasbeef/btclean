import BtcLean.Impl.ISA.X86.EngineWitnessEqualLeave

/-!
  # The checked x86-64 EQUALVERIFY rejection

  Checked claims:
  * A mismatch returns the error through Step, the execution loop
    and the public Execute method without another runtime call.
  * The actual return to 0x5000 carries the linked interface table,
    code 21 and the complete message.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {final : State}

/-- The public Execute caller receives the same non-nil interface
that Step was passed, with the complete error and message intact. -/
def EqualRejected (m : Memory) (result final : State) : Prop :=
  (∃ a b, Returns permissions result (· = a) ∧ a.pc = btcdAMD64ExecuteLoopBase + 31 ∧
    Returns permissions a (· = b) ∧ b.pc = btcdAMD64ExecuteBase + 48 ∧
    Returns permissions b (· = final)) ∧
  final.pc = 0x5000 ∧ final.regs 4 = old + 208 ∧ final.regs 5 = 0x7318 ∧
  final.regs 14 = 0x6000 ∧ final.fsBase = 0 ∧ final.regs 46 = 0 ∧ final.regs 47 = 0 ∧
  final.regs 0 = btcdAMD64ErrorITabBase ∧ final.regs 3 = window 5 ∧
  (final.regs 0 == 0) = false ∧
  Btcd.RiscV.Text.Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab final.mem ∧
  ErrorAt final.mem (final.regs 3) 21 (window 6) 21 ∧
  stringBytes final.mem (window 6) 21 = VerifyMessage.bytes ∧
  final.mem = result.mem ∧ Core.Heap.Preserved live old 296 m final.mem

/-- The linked epilogues propagate the mismatch to the original
caller, restoring its stack, base, thread and zero register. -/
theorem EqualReturns.reject (run : EqualReturns y result)
    (done : VerifiedEqual m sig h signature key u y left right)
    (miss : Hash160.hash160 key.data ≠ h) (images : Images permissions live old m)
    (drop : DropImages permissions live old m) : ∃ final, EqualRejected m result final := by
  obtain ⟨_, _, _, _, _, _, _, value⟩ := done.result.returned
  rw [ite_eq_right miss] at value
  obtain ⟨tab, ptr, err, bytes⟩ := value
  have kept := done.kept
  rw [← run.memory] at kept
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨caller, original, outer, base, _, inner, saved, _⟩ := run.saved
  have entry := leaveFailedStep (f := result.flags) (fs := result.fsBase)
    method.1 method.2.1 read (run.pair.1.trans tab) run.top saved inner
  rw [← run.pc] at entry
  obtain ⟨q, a, call, ret, step, pc, stack, _, g, fs, lo, hi, mem, tag, obj⟩ := entry
  obtain ⟨r, b, path, decode, last, addr, top, _, tg, tls, l, h, heap, tag', obj'⟩ :=
    leaveFailedLoop (m := a.mem) (f := a.flags) (fs := a.fsBase)
      (by rw [mem]; exact loop.1) loop.2.1 read (tag.trans (run.pair.1.trans tab))
      stack (by rw [mem]; exact base) (by rw [mem]; exact outer)
  rw [← pc] at path
  have same := heap.trans mem
  obtain ⟨w, final, tail, dec, exit, dest, sp, bp, thread, seg, low, high, still, typ, data⟩ :=
    leaveWrapper (bp := 0x7318) (ra := 0x5000) (m := b.mem) (f := b.flags) (fs := b.fsBase)
      (by rw [same]; exact wrapper.1) wrapper.2.1 read top (by rw [same]; exact original)
      (by rw [same]; exact caller) (by decide)
  rw [← addr] at tail
  have returned := still.trans same
  have table := typ.trans (tag'.trans (tag.trans (run.pair.1.trans tab)))
  have pointer := data.trans (obj'.trans (obj.trans run.pair.2))
  refine ⟨final, ⟨a, b, ⟨q, a, call, ret, step, rfl⟩, pc, ⟨r, b, path, decode, last, rfl⟩,
    addr, w, final, tail, dec, exit, rfl⟩, dest, sp, bp,
    thread.trans (tg.trans (g.trans run.thread.1)), seg.trans (tls.trans (fs.trans run.thread.2)),
    low.trans (l.trans (lo.trans run.zero.1)), high.trans (h.trans (hi.trans run.zero.2)),
    table, pointer.trans ptr, ?_, ?_, ?_, ?_, returned, ?_⟩
  · rw [table]; decide
  · rw [returned]
    exact (drop.table.after kept).1
  · rw [returned, run.memory, pointer]
    exact err
  · rw [returned, run.memory]
    exact bytes
  rw [returned]
  exact kept

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

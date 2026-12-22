import RattleOpcodeReturn

/-!
  # Forwarding the CHECKSIG result to Step

  Checked claims:
  * Both checked returns preserve the two error words and all of RAM.
  * A single empty item reaches the original Step frame exactly six cycles later.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64.EngineWitness (window live old)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

variable {m : Memory} {sig h : List UInt8} {signature key : BtcLean.Script.Token}
  {z s e f : State} {addr width : Word} {i count : Nat}

/-- Both enclosing checked RETs forward the actual nil result
through +624 and finally to Step+331. -/
theorem opcode_returns {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits)
    (call : CheckSigCall m sig h signature key z s) (code : DispatchImages permissions live old m) :
    Segment permissions f (fun k result => k = 6 ∧ EqualReturns f result) := by
  have kept := stored.keptWith orig call
  have links := stored.linksWith orig call
  have dispatch := code.dispatch.after kept
  have execute := code.execute.after kept
  obtain ⟨first, link, second, dest, saved, tls⟩ := links
  obtain ⟨_, pc, top, _, thread, _, lo, hi, _⟩ := id stored
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨user, _, mid, path, run, firstRet, n, addr, rsp, _, g, fs, l, r, mem, tag, obj⟩ :=
    leave_sig_dispatch (r := f.regs) (f := f.flags) (fs := f.fsBase)
      dispatch.1 dispatch.2.1 (by decide) read top first link
  rw [← pc] at path run user firstRet
  obtain ⟨_, _, result, via, tail, secondRet, j, here, stack, bp, tg, seg, low, high,
    heap, tab, ptr⟩ :=
    leave_opcode (m := mid.mem) (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (by rw [mem]; exact execute.1) execute.2.1 (by decide) read rsp
      (by rw [mem]; exact second) (by rw [mem]; exact dest)
  rw [← addr] at via tail secondRet
  refine ⟨user, _, result, path.trans via, Runs.append run tail, by rw [n, j],
    ⟨mid, firstRet, addr, secondRet⟩,
    here, stack, bp, ⟨tg.trans (g.trans thread), seg.trans (fs.trans tls)⟩,
    ⟨low.trans (l.trans lo), high.trans (r.trans hi)⟩, ⟨tab.trans tag, ptr.trans obj⟩,
    heap.trans mem, ?_⟩
  rw [heap, mem]
  exact saved

/-- Once CHECKSIG has published the nil slice and returned through
its dispatcher, the checked outer epilogues restore Step at depth one. -/
theorem false_item_step {init : Nat → Word} {bits : Word}
    (orig : SigOrigin s e bits)
    (stored : SigStored s e f)
    (call : CheckSigCall m sig h signature key z s)
    (size : h.length = 20) (fixed : SigConstructor m init sig s.mem)
    (ok : RV64.EngineWitness.Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    Segment permissions f (fun k last => k = 6 ∧ SigStep m i sig h s e f last init bits) := by
  apply Segment.mono (opcode_returns (addr := 0) (width := 0) stored orig call
    (EngineWitness.DigestLayout.dispatchCodeIn ok))
  rintro _ last ⟨rfl, leave⟩
  have held := SigStoredAt.higherWith (addr := 0) (width := 0) stored orig
  have after := held.controlsWith (i := i) call size fixed
  refine ⟨rfl, orig, stored, leave, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [leave.memory]
  · exact SigStoredAt.keptWith (addr := 0) (width := 0) stored orig call
  · exact after.fixed
  · exact after.context
  · exact SigStoredAt.fieldsWith (addr := 0) (width := 0) stored orig
  · exact after.endAt
  exact after.count

#assert_axioms opcode_returns
#assert_axioms false_item_step

end BtcLean.Impl.ISA.X86.Rattle

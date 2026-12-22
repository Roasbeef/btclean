import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupInline

/-!
  # The resolved P2SH backup copy

  The linked CALL pushes +1397. Its PLT stub reads the loader's
  slot and invokes the same deterministic copy used by the stack
  insertion helper. The next MOV copies the return pointer.

  Checked claims:
  * The library receives the measured source, size, destination and return address.
  * The source and destination cursors and all earlier allocations survive.
  * Every byte in the reserved payload matches the corresponding source byte.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

/-- For a bulk transfer the actual PLT and resolved request supply
the destination contents and the return to the shared increment. -/
theorem Ready.bulkCopy (h : Ready second ptr n s)
    (code : Mapped coreAMD64VerifyScriptBase verdictCode s.mem)
    (ex : UserSpan permissions.executable coreAMD64VerifyScriptBase verdictCode.size)
    (read : UserSpan permissions.readable ptr n) (span : Span (occupied vector) ptr n)
    (gap : DisjointRead (sp + 1864#64) 8 ptr n)
    (bulk : 1 < n) (small : n ≤ 520) (supply : Supply s.mem 2) :
    ∃ t, Copied second ptr n s t := by
  have fresh := bufferFresh second small
  have phase := backupMove (r := s.regs) (f := s.flags) (fs := s.fsBase) code ex
    h.caller.2.1 (writable (by decide) (by decide))
  have pc := h.pc
  rw [ite_eq_right (by omega)] at pc
  rw [← pc] at phase
  obtain ⟨_, a, trace, loc, tls, mem, rsp, bp, err, src, dest, vec, len, dst, arg, size⟩ := phase
  have path : CheckedTrace permissions s a := trace
  have next := (supply.path path).2
  have link : readLE a.mem (a.regs 4) 8 = coreAMD64VerifyScriptBase + 1397 := by
    rw [rsp, mem]
    exact Scan.read_eight ..
  rw [h.args.1] at dst
  rw [h.args.2.1] at arg
  rw [h.args.2.2] at size
  obtain ⟨b, via, moved⟩ := Memmove.invoke (r := a.regs) (f := a.flags) (fs := a.fsBase)
    next (transfer (occupied (buffer second))) (by rw [rsp]; decide)
    (by rw [rsp]; exact readable (by decide))
    (by rw [rsp]; exact earlier second (initial (held (by decide))))
    (by rw [link]; decide) size bulk small (by rw [arg]; exact read)
    (by rw [arg]; exact earlier second span)
    (by rw [dst]; exact fresh.2.1) (by rw [dst]; exact fresh.1.2.2)
  have entry : (⟨0 + coreAMD64MemmovePLTBase, a.regs, a.flags, a.mem, a.fsBase⟩ : State) = a := by
    rw [VectorFrame.zeroAdd, ← loc]
  rw [entry] at moved via
  rw [link, rsp, arg, dst] at via
  obtain ⟨⟨ret, stack, segment, saved, keep⟩, value, copied⟩ := moved
  rw [link] at ret
  rw [rsp] at stack
  rw [dst] at value
  rw [arg, dst] at copied
  have text := keep.mapped (earlier second (initial (held (by decide +kernel))))
    (Eval.preserve path code ex)
  have resume := backupResume (r := b.regs) (f := b.flags) (fs := b.fsBase) text ex
  rw [← ret] at resume
  obtain ⟨_, t, back, done, fs, same, top, frame, status, old, target, base, ptrReg, count⟩ :=
    resume
  obtain ⟨thread, _, cbp, cerr⟩ := h.caller
  refine ⟨t, ?_, done, ⟨fs.trans (segment.trans (tls.trans thread)), top.trans stack,
    frame.trans ((saved 5 (by decide)).trans (bp.trans cbp)),
    status.trans ((saved 15 (by decide)).trans (err.trans cerr))⟩,
    ⟨old.trans ((saved 3 (by decide)).trans (src.trans h.slots.1)),
    target.trans ((saved 13 (by decide)).trans (dest.trans h.slots.2.1)),
    base.trans ((saved 14 (by decide)).trans (vec.trans h.slots.2.2))⟩,
    ⟨ptrReg.trans value, count.trans ((saved 12 (by decide)).trans (len.trans h.args.2.2))⟩,
    ?_, ?_⟩
  · rw [Via, ite_eq_right (by omega)]
    exact ⟨b, via.prepend path, back⟩
  · intro x k active away
    rw [same, keep.read active, mem, away.read_store]
  intro i hi
  have writes : Scan.Framed s.mem a.mem (sp + 1864#64) 8 := by
    rw [mem]
    exact fun _ _ away => away.read_store _ _
  rw [same, copied i hi, writes.byte gap hi]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

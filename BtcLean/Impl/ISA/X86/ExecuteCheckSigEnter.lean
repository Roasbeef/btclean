import BtcLean.Impl.ISA.X86.ExecuteCheckSigPrepare

/-!
  # Entering the pinned x86-64 legacy signature verifier

  Checked claims:
  * The flag test on this path depends only on bit 20.
  * The handler reloads the key words and pushes its own +2010 link.
  * The same nonempty signature and the reached VM become the remaining arguments.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t : State}

/-- The constructor receives both full slices and the same VM.
The handler saves the signature header, clears the scratch objects
and pushes the final CALL link. -/
structure BaseCall (p : Permissions) (sp vm : Word) (s t : State) : Prop where
  /-- The checked client path reaches the linked constructor. -/
  trace : CheckedTrace p s t
  /-- The constructor PC is the one in the linked image. -/
  pc : t.pc = btcdAMD64NewBaseSigVerifierBase
  /-- The nested frame retains all saved registers. -/
  frame : t.regs 4 = sp + 288 ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The receiver is the VM reloaded from the argument area. -/
  engine : t.regs 9 = vm
  /-- The public key slice comes from the three actual saved slots. -/
  key : t.regs 0 = readLE s.mem (sp + 712) 8 ∧ t.regs 3 = readLE s.mem (sp + 656) 8 ∧
    t.regs 1 = readLE s.mem (sp + 688) 8
  /-- The signature comes from the second pop result. -/
  signature : t.regs 7 = s.regs 0 ∧ t.regs 6 = s.regs 3 ∧ t.regs 8 = s.regs 1
  /-- The linked CALL pushes the address after the constructor call. -/
  link : readLE t.mem (sp + 288) 8 = btcdAMD64OpcodeCheckSigBase + 2010
  /-- Other than the copy of the signature header and the return link,
  the path writes only the 592-byte region covering the two objects. -/
  memory : ∃ heap, Framed (saveSignature s.mem sp (s.regs 0) (s.regs 3) (s.regs 1))
      heap (sp + 720) 592 ∧
    t.mem = storeLE 8 heap (sp + 288) (btcdAMD64OpcodeCheckSigBase + 2010)

/-- From the second pop, a nonempty signature and the legacy VM fields
lead to newBaseSigVerifier with the two slices in the actual argument registers. -/
theorem enterBaseWith {bits : Word}
    (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + 113) (top : s.regs 4 = sp + 296)
    (ok : s.regs 7 = 0) (engine : readLE s.mem (sp + 1392) 8 = vm)
    (nonempty : s.regs 3 ≠ 0) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (access : UserSpan p.readable vm 440) (away : DisjointRead sp 1400 vm 440)
    (program : readLE s.mem (vm + 392) 8 = 0) (flags : readLE s.mem (vm + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE s.mem (vm + 424) 8 = 0) :
    ∃ t, BaseCall p sp vm s t := by
  obtain ⟨_, u, first, before, rsp, bp, thr, tls, left, right, arg, x, y, z, heap⟩ :=
    saveCheckSig (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write read
      top ok engine
  rw [← pc] at first
  have save : Framed s.mem u.mem (sp + 648) 64 := heap ▸ saveSignature_framed _ _ _ _ _
  have safe := away.storeField 648 64 (by decide)
  have nil := (save _ _ (safe.field 392 8 (by decide))).trans program
  obtain ⟨_, v, choose, site, st, prev, thread, base, a, b, recv, ax, bx, cx, ptr, n, mem⟩ :=
    selectLegacyWith (r := u.regs) (f := u.flags) (fs := u.fsBase) (Eval.preserve first mapped ex)
      ex rsp arg access nil ((save _ _ (safe.field 0 4 (by decide))).trans flags) clear
      ((save _ _ (safe.field 424 8 (by decide))).trans taproot) (by rw [y]; exact nonempty)
  rw [← before] at choose
  have path := first.trans choose
  obtain ⟨w, prep, after, regs, seg, frame⟩ :=
    prepareObjects (Eval.preserve path mapped ex) ex write access site st recv ptr n
      (a.trans (left.trans lo)) (b.trans (right.trans hi)) away (mem ▸ nil)
  obtain ⟨sp', bp', th', lo', hi', vm', ax', bx', cx'⟩ := regs
  have trace := path.trans prep
  obtain ⟨_, t, call, entry, sp₁, bp₁, g, fs₁, l, h, vm₁, p₁, n₁, k₁, d, e, c, push⟩ :=
    callBaseVerifier (r := w.regs) (f := w.flags) (fs := w.fsBase)
      (Eval.preserve trace mapped ex) ex write read (sp'.trans st)
  rw [← after] at call
  refine ⟨t, trace.trans call, entry,
    ⟨sp₁, bp₁.trans (bp'.trans (prev.trans bp)), g.trans (th'.trans (thread.trans thr)),
      fs₁.trans (seg.trans (base.trans tls)), l.trans (lo'.trans (a.trans (left.trans lo))),
      h.trans (hi'.trans (b.trans (right.trans hi)))⟩,
    vm₁.trans (vm'.trans recv), ?_, ⟨d.trans (ax'.trans (ax.trans x)),
      e.trans (bx'.trans (bx.trans y)), c.trans (cx'.trans (cx.trans z))⟩, ?_,
    w.mem, ?_, push⟩
  · rw [p₁, n₁, k₁, frame, frame, frame, mem, heap]
    · simp (disch := decide) only [saveSignature, DisjointRead.read_field, and_self]
    all_goals exact DisjointRead.atOffsets _ (by decide)
  · rw [push]
    exact Btcd.RiscV.readLE_store64 ..
  rw [← heap, ← mem]
  exact frame

/-- The clear-flags second pop also reaches the legacy verifier constructor. -/
theorem enterBase (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (write : UserSpan p.writable sp 1400) (read : UserSpan p.readable sp 1400)
    (pc : s.pc = btcdAMD64OpcodeCheckSigBase + 113) (top : s.regs 4 = sp + 296)
    (ok : s.regs 7 = 0) (engine : readLE s.mem (sp + 1392) 8 = vm)
    (nonempty : s.regs 3 ≠ 0) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (access : UserSpan p.readable vm 440) (away : DisjointRead sp 1400 vm 440)
    (program : readLE s.mem (vm + 392) 8 = 0) (flags : readLE s.mem (vm + 0) 4 = 0)
    (taproot : readLE s.mem (vm + 424) 8 = 0) :
    ∃ t, BaseCall p sp vm s t :=
  enterBaseWith mapped ex write read pc top ok engine nonempty lo hi access away
    program flags rfl taproot

end BtcLean.Impl.ISA.X86.Execute

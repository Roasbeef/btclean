import BtcLean.Impl.ISA.X86.ExecuteValueFrame

/-!
  # The x86-64 parser selects the legacy encoding path

  Checked claims:
  * On nonempty signatures with bit 11 clear, the checked path
    reads the hash type and calls the encoding check.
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

variable {s t u v : State}

/-- The parser's checked path presents the actual signature to the
encoding routine, shortening the length by exactly one. -/
theorem callEncodingWith {bits : Word}
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 136).toNat)
    (pc : s.pc = btcdAMD64ParseBaseSigAndPubkeyBase) (top : s.regs 4 = sp + 136)
    (access : UserSpan p.readable (s.regs 9) 4) (flags : readLE s.mem (s.regs 9) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 11 = false)
    (away : DisjointRead sp 200 (s.regs 9) 4)
    (positive : 0 < (s.regs 6).toNat)
    (sig : UserSpan p.readable (s.regs 7 + (s.regs 6 + (-1))) 1)
    (gap : DisjointRead sp 200 (s.regs 7 + (s.regs 6 + (-1))) 1) :
    ∃ t, EncodingCall p sp s t := by
  obtain ⟨_, u, start, first, rsp, bp, g, tls, l, h, e, a, b, c, x, y, z, n, saved⟩ :=
    valueStart (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top positive
  rw [← pc] at start
  obtain ⟨_, v, save, second, regs, seg, mem⟩ :=
    saveValues (r := u.regs) (f := u.flags) (fs := u.fsBase)
      (Eval.preserve start mapped ex) ex write rsp
  rw [← first] at save
  have heap : v.mem = valueFields s.mem sp s.regs := by
    rw [mem, saved]
    simp only [valueFields, valueSpills, e, n, z, x, b, c, a]
    rfl
  have frame : Framed s.mem v.mem sp 200 := heap.symm ▸ valueFields_framed _ _ _
  have run := start.trans save
  obtain ⟨_, w, read, third, stack, base, thread, fs, lo, hi, vm, ptr, _, len, cap, store⟩ :=
    readHashTypeWith (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve run mapped ex) ex write (by rw [regs, rsp])
      (by rw [regs, e]; exact access) (by rw [regs, e, frame _ _ away, flags]) clear
      (by rw [regs, x, y]; exact sig)
  rw [← second] at read
  have reached := run.trans read
  obtain ⟨_, t, trace, dest, top, fp, th, seg', l', h', e', x', y', z', ret⟩ :=
    invokeEncoding (r := w.regs) (f := w.flags) (fs := w.fsBase)
      (Eval.preserve reached mapped ex) ex write (by rw [stack, regs, rsp])
  rw [← third] at trace
  refine ⟨t, reached.trans trace, dest, top, ?_⟩
  rw [fp, base, th, thread, seg', fs, l', lo, h', hi, e', vm, x', ptr, y', len,
    z', cap, ret, store, regs, x, y, frame _ _ gap, heap, seg, tls, bp, g, l, h, e, n, z]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With all flags clear the parser also reaches the encoding call. -/
theorem callEncoding
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey s.mem)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 136).toNat)
    (pc : s.pc = btcdAMD64ParseBaseSigAndPubkeyBase) (top : s.regs 4 = sp + 136)
    (access : UserSpan p.readable (s.regs 9) 4) (flags : readLE s.mem (s.regs 9) 4 = 0)
    (away : DisjointRead sp 200 (s.regs 9) 4)
    (positive : 0 < (s.regs 6).toNat)
    (sig : UserSpan p.readable (s.regs 7 + (s.regs 6 + (-1))) 1)
    (gap : DisjointRead sp 200 (s.regs 7 + (s.regs 6 + (-1))) 1) :
    ∃ t, EncodingCall p sp s t :=
  callEncodingWith mapped ex write guard room pc top access flags rfl away positive sig gap

end BtcLean.Impl.ISA.X86.Execute

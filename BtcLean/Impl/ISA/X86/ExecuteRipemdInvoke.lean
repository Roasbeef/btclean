import BtcLean.Impl.ISA.X86.ExecuteRipemdInitial

/-!
  # The checked x86-64 path into the RIPEMD-160 Write method

  Checked claims:
  * The wrapper reaches Write with the initialized object in RAX
    and the original three slice words in RBX, RCX and RDI.
  * Every write lies below the caller's input bytes and the mapped
    wrapper remains available throughout.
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

/-- The saved pointers, digest, return area and link lie inside
the first 216 bytes from the Write entry stack pointer. -/
theorem beforeWrite_framed (m : Memory) (sp bp ptr : Word) :
    Framed m (beforeWrite m sp bp ptr) sp 216 := by
  intro a n away
  exact (ripemdInit_framed _ sp a n away).trans
    ((ripemdClear_framed _ sp a n away).trans (ripemdSave_framed m sp bp ptr a n away))

variable {s : State}

/-- The wrapper checks its guard and calls the mapped Write method.
The complete digest initialization uses the caller's actual input. -/
theorem invokeWrite (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 s.mem)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (write : UserSpan p.writable sp 216)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 136).toNat)
    (pc : s.pc = btcdAMD64Ripemd160Base)
    (top : s.regs 4 = sp + 176) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64RipemdWriteBase ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 168 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = sp + 64 ∧ t.regs 3 = s.regs 0 ∧ t.regs 1 = s.regs 3 ∧
      t.regs 7 = s.regs 1 ∧ t.mem = beforeWrite s.mem sp (s.regs 5) (s.regs 0) ∧
      Ripemd.Initial t.mem (t.regs 0) := by
  have safe := missesText write ex
  obtain ⟨_, a, path, next, pointer, bp, g, tls, z, z', ptr, len, cap, mem⟩ :=
    ripemdStart (f := s.flags) (fs := s.fsBase) mapped ex write guard room top lo hi
  rw [← pc] at path
  have first : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 a.mem := by
    rw [mem]
    exact (ripemdSave_framed _ _ _ _).mapped safe mapped
  obtain ⟨_, b, run, more, rsp, rbp, gp, base, low, high, src, n, room', ctx, ready⟩ :=
    ripemdBuffer (f := a.flags) (fs := a.fsBase) first ex write pointer z z'
  rw [← next] at run
  have second : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 b.mem := by
    rw [ready]
    exact (ripemdClear_framed _ _).mapped safe first
  obtain ⟨_, t, call, entry, stack, frame, thread, fs, l, h, obj, x, y, k, state⟩ :=
    ripemdWrite (f := b.flags) (fs := b.fsBase) second ex write (rsp.trans pointer) low high ctx
  rw [← more] at call
  refine ⟨t, path.trans (run.trans call), entry, stack, frame.trans (rbp.trans bp),
    thread.trans (gp.trans g), fs.trans (base.trans tls), l, h, obj,
    x.trans (src.trans ptr), y.trans (n.trans len), k.trans (room'.trans cap), ?_, ?_⟩
  · rw [state, ready, mem]
    rfl
  rw [state, obj]
  exact ripemdInitial _ _

end BtcLean.Impl.ISA.X86.Execute

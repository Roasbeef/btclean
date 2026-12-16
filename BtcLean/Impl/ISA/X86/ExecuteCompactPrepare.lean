import BtcLean.Impl.ISA.X86.ExecuteCompactFill

/-!
  # The count writer with its caller saves

  Checked claims:
  * The guard, four saves and checked count stores reach the selected method load.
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

/-- The method load sees the original writer and scratch operands
alongside the saved caller words and selected count bytes. -/
theorem compactPrepare
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf s.mem)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (write : UserSpan p.writable sp 88)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 40).toNat)
    (buf : UserSpan p.writable (s.regs 6) 8)
    (pc : s.pc = btcdAMD64WriteVarIntBufBase) (top : s.regs 4 = sp + 40)
    (len : s.regs 8 = 8) (cap : s.regs 9 = 8) (limit : (s.regs 7).toNat < 2 ^ 32) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64WriteVarIntBufBase + compactSite (s.regs 7) ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 32 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 ∧ t.regs 6 = s.regs 6 ∧
      t.regs 7 = s.regs 7 ∧ t.regs 9 = 8 ∧
      t.mem = compactBytes
        (compactSaved s.mem sp (s.regs 5) (s.regs 0) (s.regs 3) (s.regs 6))
        (s.regs 6) (s.regs 7) := by
  obtain ⟨_, u, run, site, regs, fs, mem⟩ :=
    compactStart (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at run
  obtain ⟨t, filled⟩ := compactFill (Eval.preserve run mapped ex) ex
    (by rw [regs]; exact buf) site (by rw [regs]; exact len)
    (by rw [regs]; exact cap) (by rw [regs]; exact limit)
  refine ⟨t, run.trans filled.trace, ?_⟩
  simp (disch := decide) only [filled.regs, filled.pc, filled.mem, filled.fs, regs, fs, mem]
  repeat' first | exact cap | constructor

end BtcLean.Impl.ISA.X86.Execute

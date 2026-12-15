import BtcLean.Impl.ISA.X86.ExecuteCloneHeader
import BtcLean.Impl.ISA.X86.ExecuteCloneRows

/-!
  # From the output table to the local transaction header

  Checked claims:
  * The clear and field stores reach the input-record branch with the original
    transaction in DX and the completed local in memory.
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


/-- The clear and both field groups form a single checked run from
the output-table response to the input-record setup. -/
theorem cloneBuild {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0)
    (savedTx : readLE m (sp + 248#64) 8 = tx)
    (read : UserSpan p.readable tx 64) (gap : DisjointRead sp 256 tx 64) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 122, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 242 ∧ t.regs 2 = tx ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.mem = cloneHeaderMem m sp tx (r 0)) := by
  obtain ⟨init, s, first, pc, blank, regs, tls⟩ :=
    cloneBlank (f := f) (fs := fs) mapped ex write top lo hi
  have saved : readLE s.mem (sp + 248#64) 8 = tx := by
    rw [blank, cloneBlank_frame _ _ (DisjointRead.atOffsets sp (by decide)), savedTx]
  obtain ⟨_, t, second, pc', tx', ax, stack', bp, g, tls', low, high, inputs⟩ :=
    cloneInputs (f := s.flags) (fs := s.fsBase) (r := s.regs) (Eval.preserve first mapped ex) ex
      write stack (by rw [regs]; exact top) saved (by simpa using read.field 0 4 (by decide))
  rw [← pc] at second
  have run := first.trans second
  obtain ⟨_, v, third, pc'', dx, stack'', bp', g', tls'', l, h, outputs⟩ :=
    cloneOutputs (f := t.flags) (fs := t.fsBase) (r := t.regs) (Eval.preserve run mapped ex)
      ex write stack (by rw [stack', regs]; exact top)
      (by rw [tx']; exact read.field 56 4 (by decide))
      (by rw [tx']; exact gap.field 56 4 (by decide))
  rw [← pc'] at third
  refine ⟨init, v, run.trans third, pc'', dx.trans tx', ?_⟩
  rw [stack'', stack', bp', bp, g', g, tls'', tls', tls, l, low, h, high,
    outputs, tx', ax, inputs, blank, regs]
  exact ⟨top, rfl, rfl, rfl, lo, hi, rfl⟩

end BtcLean.Impl.ISA.X86.Execute

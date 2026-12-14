import BtcLean.Impl.ISA.RV64.ExecuteHashCopies

/-!
  # The checked RV64 Hash160 return

  Checked claims:
  * Both digest copies preserve the link at the stack pointer.
  * Hash160 returns to the saved caller via its checked JALR after
    restoring the 120-byte frame.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}


/-- The linked epilogue restores the enclosing SP and uses the actual
saved link in its final JALR. -/
theorem hashLeave (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64Hash160Base + 554, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- Following the actual Ripemd160 return, Hash160 transfers both
copies and follows its saved link to the opcode handler. -/
theorem returnHash (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 s.mem)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (temp : DisjointRead (sp + 100) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (last : DisjointRead (sp + 128) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable sp 120) (write : Span p.writable sp 148)
    (pc : s.pc = btcdRV64Hash160Base + 222) (top : s.regs 2 = sp)
    (saved : readLE s.mem sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    Returns p s (fun t => t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = s.regs 27 ∧
      ∃ mid, Prefix s.mem mid (sp + 8) (sp + 100) 20 20 ∧
        Prefix mid t.mem (sp + 100) (sp + 128) 20 20) := by
  obtain ⟨a, path, epilogue, stack, thread, mid, first, second⟩ :=
    hashCopies mapped ex temp last read write pc top
  have clean : DisjointRead (sp + 100) 20 sp 8 := by
    simpa using DisjointRead.atOffsets sp (src := 0) (dst := 100)
      (count := 8) (width := 20) (by decide)
  have clear : DisjointRead (sp + 128) 20 sp 8 := by
    simpa using DisjointRead.atOffsets sp (src := 0) (dst := 128)
      (count := 8) (width := 20) (by decide)
  have retained := (second.1 _ _ clear).trans ((first.1 _ _ clean).trans saved)
  obtain ⟨before, t, run, ret, step, dest, tp, tg, same⟩ :=
    hashLeave (path.mapped mapped ex.2) ex stack retained even link
  rw [← epilogue] at run
  exact ⟨before, t, path.trans run, ret, step, dest, tp,
    tg.trans thread, mid, first, same.symm ▸ second⟩

end BtcLean.Impl.ISA.RV64.Execute

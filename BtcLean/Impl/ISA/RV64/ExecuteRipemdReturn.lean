import BtcLean.Impl.ISA.RV64.ExecuteDigestCopy

/-!
  # The linked RV64 Ripemd160 return

  Checked claims:
  * The caller's destination receives all twenty bytes of the
    Sum output through the original unrolled copy.
  * The checked return restores the 168-byte frame and the
    caller's saved return link.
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


private theorem prepare (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 346, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base + 354 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 2 + 176 ∧ t.regs 7 = r 2 + 44 ∧ t.mem = m) := by
  rv_block mapped 354
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked epilogue restores the enclosing SP and uses the actual
saved link in its final JALR. -/
theorem ripemdLeave (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64Ripemd160Base + 514, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 168 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- Starting at the actual Sum return, the linked copy reads each
byte of the local array and Ripemd160 returns through its saved link. -/
theorem returnRipemd (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 s.mem)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead (sp + 176) 20 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (read : Span p.readable (sp + 44) 20) (write : Span p.writable (sp + 176) 20)
    (pc : s.pc = btcdRV64Ripemd160Base + 346) (top : s.regs 2 = sp)
    (saved : readLE s.mem sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    Returns p s (fun t => t.pc = ra ∧ t.regs 2 = sp + 168 ∧ t.regs 27 = s.regs 27 ∧
      Prefix s.mem t.mem (sp + 44) (sp + 176) 20 20) := by
  obtain ⟨a, setup, first, ap, ag, dst, src, mem⟩ := prepare (r := s.regs) mapped ex
  rw [← pc] at setup
  rw [top] at ap src dst
  obtain ⟨b, copy, next, bp, bg, _, _, bytes⟩ :=
    ripemdCopy (r := a.regs) (setup.mapped mapped ex.2) ex (by rw [dst]; exact safe)
      (by rw [src]; exact read) (by rw [dst]; exact write)
      (by rw [dst, src]; exact DisjointRead.atOffsets sp (by decide))
  rw [← first] at copy
  rw [dst, src, mem] at bytes
  have path : CheckedTrace p s b := setup.trans copy
  have keep : DisjointRead (sp + 176) 20 sp 8 := by
    simpa using DisjointRead.atOffsets sp (src := 0) (dst := 176)
      (count := 8) (width := 20) (by decide)
  obtain ⟨before, t, run, ret, last, dest, tp, tg, same⟩ :=
    ripemdLeave (path.mapped mapped ex.2) ex (bp.trans ap)
      ((bytes.1 _ _ keep).trans saved) even link
  rw [← next] at run
  exact ⟨before, t, path.trans run, ret, last, dest, tp,
    tg.trans (bg.trans ag), same.symm ▸ bytes⟩

end BtcLean.Impl.ISA.RV64.Execute

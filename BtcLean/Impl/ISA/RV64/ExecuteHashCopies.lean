import BtcLean.Impl.ISA.RV64.ExecuteDigestCopy

/-!
  # Both twenty-byte copies in the linked RV64 Hash160 return

  Checked claims:
  * Hash160 copies Ripemd160's output from SP +8 to SP +100.
  * The second copy uses that same local array as its source and
    writes into the return area at SP +128.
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


private theorem prepare (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 222, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 230 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 2 + 100 ∧ t.regs 7 = r 2 + 8 ∧ t.mem = m) := by
  rv_block mapped 230
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem retarget (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 390, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 394 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 2 + 128 ∧ t.mem = m) := by
  rv_block mapped 394
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked handler copies the digest to the local array and then
copies those same bytes into the caller's twenty-byte slot. -/
theorem hashCopies (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 s.mem)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (temp : DisjointRead (sp + 100) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (last : DisjointRead (sp + 128) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable sp 120) (write : Span p.writable sp 148)
    (pc : s.pc = btcdRV64Hash160Base + 222) (top : s.regs 2 = sp) :
    CheckedArrives p s (fun t => t.pc = btcdRV64Hash160Base + 554 ∧
      t.regs 2 = sp ∧ t.regs 27 = s.regs 27 ∧ ∃ mid,
        Prefix s.mem mid (sp + 8) (sp + 100) 20 20 ∧
        Prefix mid t.mem (sp + 100) (sp + 128) 20 20) := by
  obtain ⟨a, start, first, ap, ag, dst, src, mem⟩ := prepare (r := s.regs) mapped ex
  rw [← pc] at start
  rw [top] at ap src dst
  obtain ⟨b, copy, again, bp, bg, ptr, _, bytes⟩ :=
    hashLocalCopy (r := a.regs) (start.mapped mapped ex.2) ex (by rw [dst]; exact temp)
      (by rw [src]; exact read.field 8 20 (by decide))
      (by rw [dst]; exact write.field 100 20 (by decide))
      (by rw [dst, src]; exact DisjointRead.atOffsets sp (by decide))
  rw [← first] at copy
  rw [dst, src, mem] at bytes
  have path : CheckedTrace p s b := start.trans copy
  obtain ⟨c, more, output, cp, cg, fromLocal, result, cm⟩ :=
    retarget (r := b.regs) (path.mapped mapped ex.2) ex
  rw [← again] at more
  rw [bp, ap] at result
  rw [ptr, dst] at fromLocal
  have path' : CheckedTrace p s c := path.trans more
  obtain ⟨t, final, done, out, g, _, _, copied⟩ :=
    hashReturnCopy (r := c.regs) (path'.mapped mapped ex.2) ex (by rw [result]; exact last)
      (by rw [fromLocal]; exact read.field 100 20 (by decide))
      (by rw [result]; exact write.field 128 20 (by decide))
      (by rw [result, fromLocal]; exact DisjointRead.atOffsets sp (by decide))
  rw [← output] at final
  rw [result, fromLocal, cm] at copied
  exact ⟨t, path'.trans final, done, out.trans (cp.trans (bp.trans ap)),
    g.trans (cg.trans (bg.trans ag)), b.mem, bytes, copied⟩

end BtcLean.Impl.ISA.RV64.Execute

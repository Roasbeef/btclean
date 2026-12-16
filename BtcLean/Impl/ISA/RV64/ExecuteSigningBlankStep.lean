import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankClear

/-!
  # One iteration of SINGLE output blanking

  Checked claims:
  * Both slot reads use the same address before and after the amount store.
  * The checked writes clear the entire script and advance the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The caller writes one unsigned all-ones amount and a nil
script, then returns to the length test with the next index. -/
theorem signingBlankStep
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 5).toNat < (readLE m (sp + 112) 8).toNat)
    (addr : readLE m (sp + 104) 8 + (r 5 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (write : Span p.writable row 32) (align : row.toNat % 8 = 0)
    (lt : (r 5).toInt < (r 9).toInt)
    (safe : DisjointRead row 32 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (stack : DisjointRead row 32 sp 296) (table : DisjointRead row 32 slot 8)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (clear : DisjointRead row 32 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 614, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 614 ∧ t.regs 2 = sp ∧
      t.regs 5 = r 5 + 1 ∧ t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = blankRow m row) := by
  obtain ⟨a, path, pc, regs, ma⟩ := signingBlankActive mapped ex lt
  obtain ⟨b, amount, loc, s, x, scale, j, g, mb⟩ :=
    signingBlankAmount mapped ex top read aligned fit addr access active write align
  rw [← pc, ← regs, ← ma] at amount
  have store : Framed m b.mem row 32 := by
    rw [mb]
    intro k w gap
    have low := gap.storeField 0 8 (by decide)
    rw [BitVec.add_zero] at low
    exact low.read_store ..
  have img := store.mapped safe mapped
  obtain ⟨c, length, pos, sp1, x1, dst, j1, g1, mc⟩ :=
    signingBlankLength img ex s read aligned
      (by erw [x, store _ _ (stack.field 112 8 (by decide))]; exact fit)
      (by erw [x, store _ _ (stack.field 104 8 (by decide))]; exact addr)
      access ((store _ _ table).trans active) write align (by rw [x, scale])
  rw [← loc] at length
  have keep : Framed m c.mem row 32 := by
    rw [mc]
    exact Framed.write (by decide) store
  obtain ⟨d, finish, endPC, sp2, x2, j2, g2, md⟩ :=
    signingBlankClear (keep.mapped safe mapped) ex dst write align safe barrier
      ((keep _ _ clear).trans disabled) clear
  rw [← pos] at finish
  refine ⟨d, path.trans (amount.trans (length.trans finish)), endPC, sp2.trans sp1, ?_,
    j2.trans (j1.trans j), g2.trans (g1.trans g), ?_⟩
  · rw [x2, x1, x]
  rw [md, mc, mb]
  rfl

end BtcLean.Impl.ISA.RV64.Execute

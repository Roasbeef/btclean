import BtcLean.Impl.ISA.RV64.ExecuteCompactWideFill

/-!
  # The RV64 five-byte interface call

  Checked claims:
  * The live method receives a length of five and the caller capacity.
  * The checked return forwards both error words through the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The live method receives the original receiver, pointer, length
five and unchanged capacity, with the FE return site at +248. -/
theorem compactWideCall {entry : Word}
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess p.readable (r 10 + 24) 8)
    (method : readLE m (r 10 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 232, r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = btcdRV64WriteVarIntBufBase + 248 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 14 ∧ t.regs 12 = 5 ∧
      t.regs 13 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  simp only [method, BitVec.reduceAdd, site]
  exact ⟨read, _, .refl, by repeat' constructor⟩

/-- The FE epilogue reloads the caller link and returns both error words. -/
theorem compactWideReturn (link : Word)
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 248, r, m⟩ (fun t =>
      t.pc = link ∧ t.regs 2 = r 2 + 40 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute

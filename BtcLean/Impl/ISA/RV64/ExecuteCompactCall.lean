import BtcLean.Impl.ISA.RV64.ExecuteCompactFill

/-!
  # The two RV64 CompactSize dispatch sites

  Checked claims:
  * The measured indirect calls target the live writer method.
  * Each call carries its own source length and link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The byte arm sends a one-byte slice. The FD arm sends three bytes. -/
def compactLength (value : Word) : Word := if value.toNat < 253 then 1 else 3

/-- The two indirect call sites save different links. -/
def compactLink (value : Word) : Word :=
  btcdRV64WriteVarIntBufBase + (if value.toNat < 253 then 94 else 164)

/-- Both lookups call the method loaded from the live writer table.
The new slice has the original capacity and starts at the scratch pointer. -/
theorem compactCall {entry : Word} (value : Word)
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (read : DataAccess p.readable (r 10 + 24) 8)
    (method : readLE m (r 10 + 24) 8 = entry)
    (site : entry &&& ~~~1 = entry := by decide) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + (if value.toNat < 253 then 78 else 148),
      r, m⟩ (fun t =>
      t.pc = entry ∧ t.regs 1 = compactLink value ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = entry ∧
      t.regs 10 = r 11 ∧ t.regs 11 = r 14 ∧ t.regs 12 = compactLength value ∧
      t.regs 13 = r 16 ∧ t.mem = m) := by
  unfold compactLink compactLength
  split
  all_goals
    rv_block mapped
    simp only [method, BitVec.reduceAdd]
    exact ⟨read, _, .refl, site, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute

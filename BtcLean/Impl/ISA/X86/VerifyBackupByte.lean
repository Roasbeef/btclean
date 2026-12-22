import BtcLean.Impl.ISA.X86.VerifyBackupSetup

/-!
  # The one-byte P2SH backup path

  The second length test reuses the comparison with one.
  Equality selects the inline MOVZX and byte store.

  Checked claims:
  * Only the first destination byte changes before the +1400 join.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst ptr : Word} {n : Nat}

/-- A length of one selects the inline copy and reaches the cursor
increment with both vector positions and the length preserved. -/
theorem backupByte (mapped : Mapped base verdictCode m)
    (input : UserSpan p.readable (r 6) 1) (space : UserSpan p.writable (r 1) 1)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1673, r, .compare true 1 1, m, fs⟩ (fun t =>
      t.pc = base + 1400 ∧ t.fsBase = fs ∧ t.mem = storeLE 1 m (r 1) (readLE m (r 6) 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧
      t.regs 1 = r 1 ∧ t.regs 12 = r 12) := by
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨input, space, ?_⟩
  let copied := storeLE 1 m (r 1) (readLE m (r 6) 1)
  have next : Mapped base verdictCode copied := Eval.mapStore mapped ex space
  x86_block next
  exact ⟨(ex.2 1400 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify

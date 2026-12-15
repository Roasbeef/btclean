import BtcLean.Impl.ISA.RV64.ExecuteStripClear

/-!
  # Invoking Next in the separator filter

  Checked claims:
  * The client sets the script header and initial opcode ordinal.
  * Each iteration saves its locals and calls Next with the address
    of the tokenizer and the actual return link.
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

/-- The slice and negative initial ordinal occupy four receiver fields. -/
def stripInit (m : Memory) (sp ptr len cap : Word) : Memory :=
  let m := storeLE 8 m (sp + 88) ptr
  let m := storeLE 8 m (sp + 96) len
  let m := storeLE 8 m (sp + 104) cap
  storeLE 4 m (sp + 120) (-1)

/-- The cleared tokenizer receives the actual script slice. The local
output pointer remains null while the filter looks for its first separator. -/
theorem stripSetup
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 112, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + 158 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 7 = 0 ∧ t.mem = stripInit m sp (r 10) (r 11) (r 12)) := by
  iterate 3
    rv_block mapped
    simp only [top, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have ready := mapped.afterStore 4 (-1) (safe.storeField 120 4 (by decide))
  rv_block ready
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩

/-- Each loop iteration saves the output header and the cursor word. -/
def stripLocal (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 64) (r 8)
  let m := storeLE 8 m (sp + 56) (r 9)
  let m := storeLE 8 m (sp + 176) (r 7)
  storeLE 4 m (sp + 52) (r 6)

/-- Saving the locals preserves the full tokenizer at offset 88 and
passes its address to Next with a link to the filter's offset 172. -/
theorem stripInvoke
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (tok : r 5 = sp + 88) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 158, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64RemoveOpcodeRawBase + 172 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 88 ∧ t.mem = stripLocal m sp r) := by
  iterate 3
    rv_block mapped
    simp only [top, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have ready := mapped.afterStore 4 (r 6) (safe.storeField 52 4 (by decide))
  rv_block ready
  exact ⟨_, .refl, rfl, rfl, top, rfl, tok, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute

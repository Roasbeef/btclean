import BtcLean.Impl.ISA.X86.MemmoveRuntime
import BtcLean.Impl.ISA.X86.VerifyBackupSetup

/-!
  # The linked bulk backup call and the returned pointer

  The verifier passes the reloaded length to the resolved
  memmove entry. The separate +1397 return forwards the result
  to the same pointer addition used by the one-byte case.

  Checked claims:
  * The stub receives the actual source, destination, size and pushed link.
  * The continuation copies the return pointer and preserves both cursors.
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

/-- The bulk branch calls the linked memmove stub with the original
source and the fresh pointer, pushing the +1397 continuation. -/
theorem backupMove (mapped : Mapped coreAMD64VerifyScriptBase verdictCode m)
    (ex : UserSpan p.executable coreAMD64VerifyScriptBase verdictCode.size)
    (top : r 4 = sp + 1872)
    (write : UserSpan p.writable (sp + 1864) 8) :
    CheckedArrives p ⟨coreAMD64VerifyScriptBase + 1386, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 1864#64) (coreAMD64VerifyScriptBase + 1397) ∧
      t.regs 4 = sp + 1864 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = r 1 ∧ t.regs 6 = r 6 ∧ t.regs 2 = r 12) := by
  x86_block mapped
  x86_frame top
  exact ⟨write, by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Returning from the measured bulk call restores the destination
pointer in RCX immediately before the +1400 increment. -/
theorem backupResume (mapped : Mapped base verdictCode m)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1397, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1400 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 15 = r 15 ∧
      t.regs 3 = r 3 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧
      t.regs 1 = r 0 ∧ t.regs 12 = r 12) := by
  x86_block mapped 1400
  exact ⟨(ex.2 1400 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify

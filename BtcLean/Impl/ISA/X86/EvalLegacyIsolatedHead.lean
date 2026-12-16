import BtcLean.Impl.ISA.X86.EvalLegacyModeCount

/-!
  # Entry to the isolated input traversal

  The first iteration reads the ANYONECANPAY local. When it is
  set, the selected input offset supplies the original row.

  Checked claims:
  * The caller loads the current transaction's input base and reaches
    the isolated loop without changing the current index.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- A nonzero field at offset 64 takes the isolated loop entry and leaves
the transaction's input pointer in RAX. -/
theorem isolatedHead {tx : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (arg : r 15 = tx) (mask : readLE m (sp + 64) 4 = 128)
    (localRead : UserSpan p.readable (sp + 64) 4) (header : UserSpan p.readable tx 8) :
    CheckedArrives p ⟨base + 324, r, f, m, fs⟩ (fun t =>
      t.pc = base + 339 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = readLE m tx 8 ∧
      t.regs 4 = sp ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  x86_block code
  simp only [top, arg, zeroAdd, addZero, mask]
  exact ⟨localRead, header, (ex.2 339 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, top, arg, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

import BtcLean.Impl.ISA.X86.EvalLegacyOutputChoice

/-!
  # The call for one original output

  Once the signing-mode test has selected the original vector, the
  caller adds its 40-byte displacement. The row supplies the amount by
  value and the address of the embedded script object.

  Checked claims:
  * The output call preserves all loop operands and pushes the +2089 return link.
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

/-- One output contributes the amount and the address of the script
from the same active row to the linked writer call. -/
theorem outputCall {tx row : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (source : r 15 = tx)
    (address : readLE m (tx + 24) 8 + r 5 = row)
    (header : UserSpan p.readable (tx + 24) 8) (amount : UserSpan p.readable row 8)
    (link : UserSpan p.writable (sp - 8) 8) (target : (base + -9696).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 2067, r, f, m, fs⟩ (fun t =>
      t.pc = base + -9696 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (base + 2089) ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = r 13 ∧ t.regs 6 = readLE m row 8 ∧ t.regs 2 = row + 8 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = tx) := by
  x86_block code
  simp only [top, source, zeroAdd, addZero, address]
  refine ⟨header, amount, link, target, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, source⟩
  change readLE m (tx + 24) 8 + (r 5 + 8) = _
  rw [← BitVec.add_assoc, address]

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

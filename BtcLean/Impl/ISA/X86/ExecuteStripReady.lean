import BtcLean.Impl.ISA.X86.ExecuteStripFields

/-!
  # The local tokenizer loop header

  Checked claims:
  * The first entry has a zero output length, capacity and pointer,
    and carries the local tokenizer address.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

/-- The loop header holds the local tokenizer and a nil output slice. -/
def StripReady (r : Nat → Word) (sp : Word) : Prop :=
  r 2 = sp + 88 ∧ r 8 = 0 ∧ r 9 = 0 ∧ r 10 = 0 ∧ r 4 = sp + 8

/-- The linked zeroing instructions take the first jump to the shared entry. -/
theorem stripReady
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (top : r 4 = sp + 8) (dest : r 2 = sp + 88) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 128, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 168 ∧ t.mem = m ∧
      StripReady t.regs sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.fsBase = fs) := by
  x86_block mapped
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl,
    ⟨dest, rfl, rfl, rfl, top⟩, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute

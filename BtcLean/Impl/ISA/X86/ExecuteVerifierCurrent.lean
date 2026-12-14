import BtcLean.Impl.ISA.X86.ExecuteParseResult

/-!
  # The script selected by the x86-64 base verifier

  Checked claims:
  * Index one lies within the two installed scripts.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private def pick := isa_region btcdAMD64ParseBaseSigVerifier 127 32

/-- The current index passes the two-entry bound. -/
theorem getCurrent
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (engine : UserSpan p.readable vm 176)
    (receiver : readLE m (sp + 240#64) 8 = vm)
    (qty : readLE m (vm + 136) 8 = 2) (active : readLE m (vm + 152) 8 = 1) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 127, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 159 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = vm ∧ t.regs 2 = 2 ∧ t.regs 6 = 1) := by
  have picked := region_mapped code 127 32
  rw [← pick.property] at picked
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigVerifierBase + 127)
      pick.val.size := ex.field 127 32 (by decide +kernel)
  x86_block picked
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd, receiver]
  rw [qty, active, ite_eq_right (by decide)]
  exact ⟨Spend.xSlot read (by decide), engine.field 136 8 (by decide),
    engine.field 152 8 (by decide), by dsimp only; decide, _, .refl, rfl, top, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute

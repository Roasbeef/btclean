import BtcLean.Impl.ISA.X86.EvalLegacyDecision
import BtcLean.Impl.ISA.X86.EvalHashClear

/-!
  # The ordinary x86-64 legacy writer setup

  For SIGHASH_ALL the base type minus two is the full 32-bit
  minus one, while the ANYONECANPAY mask is zero. The same
  frame holds thirteen words for a fresh SHA-256 context.

  Checked claims:
  * The saved full and masked method words determine both flags.
  * The repeated store receives thirteen words and a zero value.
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

/-- The local value compared when choosing the output set. -/
def allLocal (m : Memory) (sp : Word) : Memory :=
  storeLE 4 m (sp + 40) 0xffffffff

/-- The ordinary writer setup subtracts two from the base type,
saves the result and clears its thirteen-word receiver. -/
theorem allSetup (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (df : (r dfSlot).getLsbD 0 = false)
    (read : UserSpan p.readable sp 792) (write : UserSpan p.writable sp 792)
    (kind : resize false (readLE m (sp + 68) 4) = 1)
    (full : resize false (readLE m (sp + 44) 4) = 1) :
    CheckedArrives p ⟨base + 171, r, f, m, fs⟩ (fun t =>
      t.pc = base + 218 ∧ t.fsBase = fs ∧
      t.mem = repeatWord (allLocal m sp) (sp + 624) 13 0 ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = sp + 624 ∧ t.regs 5 = 0 ∧ t.directionFlag = false) := by
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot write (by decide), ?_⟩
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind full
  rw [kind, full]
  have stored : Mapped base coreAMD64SignatureHash (allLocal m sp) :=
    Eval.mapStore code ex (Spend.xSlot write (by decide))
  x86_block stored
  have ctx : UserSpan p.writable (sp + 624) 104 := Spend.xSlot write (by decide)
  refine ⟨ctx, ?_⟩
  split_ifs with failed
  · exact ⟨(ex.2 218 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      top, rfl, rfl, rfl, rfl, rfl, df⟩
  exact (failed ⟨df, ctx.1⟩).elim

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

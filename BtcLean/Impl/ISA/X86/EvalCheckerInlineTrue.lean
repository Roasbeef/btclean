import BtcLean.Impl.ISA.X86.EvalCheckerFillTrue

/-!
  # The true result's one-byte copy in x86-64 CHECKSIG

  The comparison selects the short inline transfer.

  Checked claims:
  * One readable byte is copied into the allocated slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

private def piece := isa_region coreAMD64EvalScript 14099 16

/-- The conditional copy ends with the jump back to publication. -/
def inlineCode := piece.val

/-- The 16 instruction bytes are part of the linked interpreter. -/
theorem inline_eq : inlineCode = region coreAMD64EvalScript 14099 16 := piece.property

/-- A length of one copies the byte and rejoins the common header stores. -/
theorem inlineTrue {buf ptr : Word}
    (mapped : Mapped base inlineCode m)
    (site : base = coreAMD64EvalScriptBase + 14099)
    (ex : UserSpan p.executable base inlineCode.size)
    (reg : r 1 = ptr) (src : r 6 = buf)
    (io : UserSpan p.readable buf 1 ∧ UserSpan p.writable ptr 1) :
    CheckedArrives p ⟨base + 0, r, .compare true 1 1, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 13980 ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 3 = r 3 ∧ t.regs 1 = ptr ∧ t.regs 14 = r 14 ∧
      t.mem = storeLE 1 m ptr (readLE m buf 1) := by
  x86_block mapped
  x86_block mapped
  simp only [src, reg, zeroAdd, addZero]
  obtain ⟨source, dest⟩ := io
  refine ⟨source, dest, ?_⟩
  have stored := Eval.mapStore (v := readLE m buf 1) mapped ex dest
  x86_block stored
  subst base
  exact ⟨show (coreAMD64EvalScriptBase + 13980).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, reg, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker

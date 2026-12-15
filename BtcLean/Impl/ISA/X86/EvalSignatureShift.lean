import BtcLean.Impl.ISA.X86.EvalSignatureGrow

/-!
  # The builder's zero-byte payload shift

  Immediately before the payload loop, the builder asks memmove
  to shift the suffix at its insertion point. End insertion means
  the suffix is empty on both storage paths.

  Checked claims:
  * The direct branch locates the end using the inline object address.
  * The import receives the current end and the future end and returns to +150.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- With room to stay inline, RBP advances from the active byte
count to the first byte after the length prefix. -/
theorem inlineEnd
    (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (dst : r 3 = script) (width : r 5 = word h) :
    CheckedArrives p ⟨base + 133, r, f, m, fs⟩ (fun t =>
      t.pc = base + 136 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 3 = script ∧ t.regs 5 = script + word h ∧
      t.regs 12 = r 12 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 2 = r 2) := by
  x86_block code 136
  exact ⟨(ex.2 136 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, dst,
    by change r 5 + r 3 = _; rw [dst, width, BitVec.add_comm], rfl, rfl, rfl, rfl⟩

/-- The linked memmove call uses zero bytes, from the old end to
the future end, and saves the +150 link. -/
theorem shiftPayload
    (code : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable coreAMD64BuildSignatureScriptBase
      coreAMD64BuildSignatureScript.size)
    (top : r 4 = sp) (atEnd : r 5 = atByte)
    (size : r 14 = word n) (limit : n ≤ 520) (zero : r 2 = 0)
    (link : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64BuildSignatureScriptBase + 136, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemmovePLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64BuildSignatureScriptBase + 150) ∧
      t.regs 4 = sp - 8 ∧ t.regs 3 = r 3 ∧ t.regs 5 = atByte ∧
      t.regs 12 = r 12 ∧ t.regs 14 = word n ∧ t.regs 15 = r 15 ∧
      t.regs 7 = atByte + word n ∧ t.regs 6 = atByte ∧ t.regs 2 = 0) := by
  x86_block code
  simp only [top, atEnd, size, Tokenizer.extend_small (n := n) (by omega)]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, atEnd,
    rfl, size, rfl, BitVec.add_comm _ _, rfl, zero⟩

end BtcLean.Impl.ISA.X86.Eval.Signature

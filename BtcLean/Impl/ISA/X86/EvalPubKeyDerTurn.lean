import BtcLean.Impl.ISA.X86.EvalPubKeyDerLoop
import BtcLean.Impl.ISA.X86.EvalPubKeyDerRepeat

/-!
  # Common invariant for the x86-64 parser's two word loops

  The two copies use different source and destination registers.
  Both advance the byte counter in EDX by eight and preserve the
  caller's pointers to the compact object and the signature.

  Checked claims:
  * A checked turn preserves the live registers and copies one word.
  * Each loop exits on its third turn.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {m : Memory} {f : Flags} {old r : Nat → Word}
  {base sp fs data : Word} {first : Bool} {n : Nat}

/-- The selected loop stays at its head until the third offset has been copied. -/
def loopAt (first : Bool) (n : Nat) : Word :=
  if first then (if n = 24 then 939 else 921) else (if n = 24 then 1013 else 996)

/-- An aligned loop carries a 24-byte count, current byte offset and the
addresses and caller registers needed after that copy. -/
structure CopyLoop (first : Bool) (old : Nat → Word) (data sp : Word)
    (n : Nat) (r : Nat → Word) : Prop where
  /-- The loop count covers all but the first eight bytes. -/
  count : r 0 = 24
  /-- The current offset is relative to the aligned start. -/
  offset : r 2 = word n
  /-- The stack and saved registers have not changed. -/
  kept : r 3 = old 3 ∧ r 4 = old 4 ∧ r 5 = old 5 ∧ r 12 = old 12 ∧
    r 13 = old 13 ∧ r 14 = old 14 ∧ r 15 = old 15
  /-- The first copy retains the next integer's offset and length.
  The second retains the overflow marker. -/
  args : if first then
      r 1 = data + 8 ∧ r 9 = sp + 8 ∧ r 6 = old 6 ∧ r 7 = old 7
    else r 7 = data + 8 ∧ r 8 = sp + 8 ∧ r 1 = old 1

/-- One checked iteration writes a single word to the selected field
and advances to the next offset or to the loop exit. -/
theorem CopyLoop.step (h : CopyLoop first old data sp n r)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (valid : n = 0 ∨ n = 8 ∨ n = 16) (read : UserSpan p.readable data 32)
    (write : UserSpan p.writable sp 32) :
    CheckedArrives p ⟨base + loopAt first n, r, f, m, fs⟩ (fun t =>
      t.pc = base + loopAt first (n + 8) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 8 + word n) (readLE m (data + 8 + word n) 8) ∧
      CopyLoop first old data sp (n + 8) t.regs) := by
  have fit : (word n).toNat + 8 ≤ 24 := by rcases valid with rfl | rfl | rfl <;> decide
  have src : UserSpan p.readable (data + 8) 24 := read.field 8 24 (by decide)
  have dst : UserSpan p.writable (sp + 8) 24 := write.field 8 24 (by decide)
  obtain ⟨r3, r4, r5, r12, r13, r14, r15⟩ := h.kept
  cases first
  · obtain ⟨start, dest, marker⟩ : r 7 = data + 8 ∧ r 8 = sp + 8 ∧ r 1 = old 1 := h.args
    obtain ⟨low, t, path, pc, mem, seg, len, one, off, a, b, c, x, y, d, e, g, k⟩ :=
      secondStep (f := f) (fs := fs) code ex start dest h.count h.offset valid
        (Spend.xSlot src fit) (Spend.xSlot dst fit)
    rw [show loopAt false n = 996 by rcases valid with rfl | rfl | rfl <;> rfl]
    refine ⟨low, t, path, pc.trans ?_, seg, mem, len, off, ⟨a.trans r3, b.trans r4, c.trans r5,
      d.trans r12, e.trans r13, g.trans r14, k.trans r15⟩, ?_⟩
    · rcases valid with rfl | rfl | rfl <;> rfl
    exact And.intro x ⟨y, one.trans marker⟩
  obtain ⟨start, dest, size, arg⟩ :
      r 1 = data + 8 ∧ r 9 = sp + 8 ∧ r 6 = old 6 ∧ r 7 = old 7 := h.args
  obtain ⟨low, t, path, pc, mem, seg, len, x, off, a, b, c, cnt, pos, y, d, e, g, k⟩ :=
    firstStep (f := f) (fs := fs) code ex start dest h.count h.offset valid
      (Spend.xSlot src fit) (Spend.xSlot dst fit)
  rw [show loopAt true n = 921 by rcases valid with rfl | rfl | rfl <;> rfl]
  refine ⟨low, t, path, pc.trans ?_, seg, mem, len, off, ⟨a.trans r3, b.trans r4, c.trans r5,
    d.trans r12, e.trans r13, g.trans r14, k.trans r15⟩, ?_⟩
  · rcases valid with rfl | rfl | rfl <;> rfl
  exact And.intro x ⟨y, cnt.trans size, pos.trans arg⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey

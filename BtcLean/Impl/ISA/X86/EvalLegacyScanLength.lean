import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # Writing the separator-free script length

  The selected caller derives the length from the same inline size
  and subtracts the separator count from the first pass.

  Checked claims:
  * The low-word length reaches the CompactSize helper unchanged
    with the original receiver and a link to the second pass.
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

variable {ptr tx ctx idx : Word} {n : Nat} {counting : Bool}

/-- The real size load and subtraction of zero separators supply the
full inline length to the CompactSize writer. -/
theorem scanLength (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx false) (zero : r 2 = 0)
    (len : n = 4 ∨ n = 25) (size : readLE m (ptr + 28) 4 = word n)
    (read : UserSpan p.readable (ptr + 28) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + -6447504).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 531, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) (base + 553) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = ctx ∧ t.regs 6 = word n ∧
      t.regs 3 = ptr ∧ t.regs 5 = sp + 156 ∧ t.regs 12 = sp + 168 ∧
      t.regs 13 = ctx ∧ t.regs 14 = idx ∧ t.regs 15 = tx) := by
  obtain ⟨top, bp, it, pos, arg, bx, obj⟩ := regs
  change r 3 = ptr at bx
  change r 13 = ctx at obj
  x86_block code
  simp only [bx, top, obj, zero, zeroAdd, size, (scriptWord len).1, scriptSmall len,
    Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨read, link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, ?_,
    bx, bp, it, obj, pos, arg⟩
  rcases len with rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

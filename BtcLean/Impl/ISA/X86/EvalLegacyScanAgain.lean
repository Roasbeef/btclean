import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # Repeating after a nonseparator

  The reader's true return leads to the local opcode comparison.
  The opcode comes from a whole token, including any push payload.

  Checked claims:
  * A successful nonseparator leaves both passes' saved registers
    unchanged and advances to the next call site.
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

private theorem compareOpcode (op : UInt8) (ne : op ≠ 171) :
    (((word op.toNat).truncate 32).zeroExtend 64 ==
      ((171 : Word).truncate 32).zeroExtend 64) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have bad := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.zeroExtend,
    BitVec.truncate] at bad
  rw [show (171 : Word).toNat = 171 from rfl] at bad
  have lim := op.toNat_lt
  apply ne
  apply UInt8.toNat_inj.mp
  change op.toNat = 171
  omega

/-- A successful nonseparator read preserves the counters, sources
and loop registers and returns to the correct head for the next call. -/
theorem scanAgain {op : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx counting)
    (size : readLE m (ptr + 28) 4 = word n) (len : n = 4 ∨ n = 25)
    (ok : r 0 = 1) (opcode : readLE m (sp + 156) 4 = word op.toNat) (ne : op ≠ 171)
    (read : UserSpan p.readable (sp + 156) 4) (obj : UserSpan p.readable (ptr + 28) 4) :
    CheckedArrives p ⟨base + scanLink counting, r, f, m, fs⟩ (fun t =>
      t.pc = base + scanHead counting ∧ t.fsBase = fs ∧ t.mem = m ∧
      ScanRegs t.regs sp ptr tx ctx idx counting ∧ (counting = true → t.regs 0 = word n)) := by
  have top := regs.1
  have test : ((((1 : Word).truncate 8).signExtend 64 |>.truncate 32 |>.zeroExtend 64) == 0) =
      false := by decide
  cases counting
  · simp only [scanLink, Bool.false_eq_true, ↓reduceIte]
    x86_block code
    simp only [ok, test, ↓reduceIte, Bool.false_eq_true, false_implies, and_true]
    x86_block code
    simp only [top, zeroAdd, opcode, compareOpcode op ne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨read, (ex.2 617 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, regs⟩
  simp only [scanLink, ↓reduceIte]
  x86_block code
  simp only [ok, test, ↓reduceIte, Bool.not_false, true_implies]
  x86_block code
  simp only [top, zeroAdd, opcode, compareOpcode op ne, Bool.not_false, ↓reduceIte]
  refine ⟨read, ?_⟩
  x86_block code 484
  have src : r 13 = ptr := regs.2.2.2.2.2.2
  simp only [src, zeroAdd, size, (scriptWord len).1]
  obtain ⟨rsp, dst, it, pos, arg, bx, writer⟩ := regs
  exact ⟨obj, (ex.2 484 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨rsp, dst, it, pos, arg, bx, writer⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash

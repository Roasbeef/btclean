import BtcLean.Impl.ISA.X86.GetOpField

/-!
  # GetScriptOp between its x86-64 prologue and guard check

  The caller requests only the opcode. The proof starts at the write
  of the invalid marker. It follows the byte and length tests, including
  the zero-length check and the two unsigned opcode comparisons.

  Checked claims:
  * Exhaustion, every successful token read and every truncated push
    reach the guard check with the Lean result and precise output fields.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

variable {base p stop fs : Word} {w : Area} {m heap : Memory}
  {bytes tail : List UInt8} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem above (x y : Word) :
    (!(decide (x.toNat < y.toNat) || (x == y))) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  rw [Ne, ← BitVec.toNat_inj]
  omega

private theorem classify (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : Held w r) (fields : w.Fields m heap (p + 1) 0xff)
    (atOp : r 2 = p) (next : r 13 = p + 1) (last : r 0 = stop) :
    Arrives ⟨base + 107, r, f, heap, fs⟩ (Done base w fs m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  have view := layout.view fields.1
  have small := op.toNat_lt
  have byte : (word op.toNat).toNat = op.toNat := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have trim := low (by omega : op.toNat < 2 ^ 32)
  x86_block hm
  simp only [zeroAdd, addZero, atOp, view.opcode, trim]
  rw [above, byte]
  change Arrives ⟨(if decide (78 < op.toNat) then _ else _), _, _, _, _⟩ _
  by_cases large : 78 < op.toNat
  · rw [decide_eq_true large, ite_eq_left rfl]
    exact publish _ _ layout held fields rfl (ReadResult.single large)
  rw [decide_eq_false large, ite_eq_right (by decide : false ≠ true)]
  x86_block hm
  rw [trim, above, byte]
  change Arrives ⟨(if decide (75 < op.toNat) then _ else _), _, _, _, _⟩ _
  by_cases extended : 75 < op.toNat
  · rw [decide_eq_true extended, ite_eq_left rfl]
    obtain ⟨k, kind⟩ := prefix_of_range extended (by omega)
    exact prefixed _ _ layout held fields rfl atOp next last kind
  rw [decide_eq_false extended, ite_eq_right (by decide : false ≠ true)]
  x86_block hm 134
  exact payload (k := 0) _ _ layout held fields (Payload.direct (by omega)) rfl next last trim

private theorem start (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (fields : w.Fields m heap p 0xff) (last : r 0 = stop) :
    Arrives ⟨base + 72, r, f, heap, fs⟩ (Done base w fs m p bytes) := by
  have hm := layout.mapped fields.1
  have view := layout.view fields.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.1, fields.2.1, last]
  cases bytes with
  | nil =>
    have endEq := view.empty.mpr rfl
    rw [decide_eq_false (show ¬ p.toNat < stop.toNat by rw [endEq]; omega),
      ite_eq_left (by decide : (!false) = true)]
    exact reject _ _ layout held fields (ReadResult.empty p)
  | cons op tail =>
    rw [decide_eq_true view.live, ite_eq_right (by decide : (!true) ≠ true)]
    x86_block hm
    rw [last, view.signed]
    rw [decide_eq_false (show ¬ ((op :: tail).length : Int) ≤ 0 by simp),
      ite_eq_right (by decide : false ≠ true)]
    x86_block hm
    simp only [zeroAdd, addZero, held.2.1]
    exact classify _ _ layout held (fields.advance layout.1 _) rfl rfl last

/-- With null data output and the entry layout, the linked reader
reaches the guard check with the correct result for every script suffix. -/
theorem body (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (cursor : readLE m w.iter 8 = p) (last : r 0 = stop) (null : r 1 = 0) :
    Arrives ⟨base + 46, r, f, m, fs⟩ (Done base w fs m p bytes) := by
  have hm := layout.2.2.1
  x86_block hm
  simp only [zeroAdd, addZero, held.2.2.1]
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  x86_block image
  rw [null, ite_eq_left (by decide)]
  exact start _ _ layout held fields last

end BtcLean.Impl.ISA.X86.GetOp

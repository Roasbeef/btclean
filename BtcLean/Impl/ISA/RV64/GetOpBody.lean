import BtcLean.Impl.ISA.RV64.GetOpField

/-!
  # GetScriptOp between its RV64 prologue and guard check

  The caller asks for the opcode and passes no output vector. This
  includes GetSigOpCount. The proof starts at the write of the invalid
  marker and follows the byte, length and payload checks to the common
  guard check.

  Checked claims:
  * Exhaustion, every successful token read and every truncated push
    reach the guard check with the Lean result and precise output fields.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_signed)

set_option maxRecDepth 8192

variable {base p stop : Word} {w : Area} {m heap : Memory} {initial : Nat → Word}
  {bytes tail : List UInt8} {op : UInt8}

private theorem classify (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : Held w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (atOp : r 15 = p) (next : r 9 = p + 1) (last : r 11 = stop) :
    Arrives ⟨base + 76, r, heap⟩ (Done base w initial m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  have view := layout.view fields.1
  have byte : (word op.toNat).toNat = op.toNat := by
    have := op.toNat_lt
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_block hm
  rw [atOp, view.opcode, byte]
  change Arrives ⟨(if decide (78 < op.toNat) then _ else _), _, _⟩ _
  by_cases large : 78 < op.toNat
  · rw [decide_eq_true large, ite_eq_left rfl]
    exact publish _ layout held fields rfl (ReadResult.single large)
  rw [decide_eq_false large, ite_eq_right (by decide : false ≠ true)]
  rv_block hm
  rw [byte]
  change Arrives ⟨(if decide (75 < op.toNat) then _ else _), _, _⟩ _
  by_cases extended : 75 < op.toNat
  · rw [decide_eq_true extended, ite_eq_left rfl]
    obtain ⟨k, kind⟩ := prefix_of_range extended (by omega)
    exact prefixed _ layout held fields rfl rfl atOp next last kind
  rw [decide_eq_false extended, ite_eq_right (by decide : false ≠ true)]
  exact payload (k := 0) _ layout held fields (Payload.direct (by omega)) rfl next last
    (extend_small (by omega : op.toNat < 2 ^ 31)).symm

private theorem start (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : Held w initial r) (fields : w.Fields m heap p 0xff) (last : r 11 = stop) :
    Arrives ⟨base + 56, r, heap⟩ (Done base w initial m p bytes) := by
  have hm := layout.mapped fields.1
  have view := layout.view fields.1
  rv_block hm
  rw [held.2.1, fields.2.1, last]
  cases bytes with
  | nil =>
    have endEq := view.empty.mpr rfl
    rw [decide_eq_true (show stop.toNat ≤ p.toNat by rw [endEq]), ite_eq_left rfl]
    exact reject _ layout held fields (ReadResult.empty p)
  | cons op tail =>
    rw [decide_eq_false (Nat.not_le.mpr view.live), ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    rw [last, view.subw, word_signed (by have := view.bound; omega)]
    change Arrives ⟨(if decide (((op :: tail).length : Int) ≤ 0) then _ else _), _, _⟩ _
    rw [decide_eq_false (show ¬ ((op :: tail).length : Int) ≤ 0 by simp),
      ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    rw [held.2.1]
    exact classify _ layout held (fields.advance layout.1 _) rfl rfl last

/-- With null data output and the entry layout, the linked reader
reaches the guard check with the correct result for every script suffix. -/
theorem body (r : Nat → Word) (layout : w.Layout base coreRV64GetOp m p stop bytes)
    (held : Held w initial (put r 8 (r 10))) (cursor : readLE m w.iter 8 = p)
    (last : r 11 = stop) (marker : r 15 = 0xff) :
    Arrives ⟨base + 40, r, m⟩ (Done base w initial m p bytes) := by
  have hm := layout.2.2.1
  have dst : r 12 = w.dst := held.2.2.1
  have null : r 13 = 0 := held.2.2.2.1
  rv_block hm
  rw [dst, marker]
  have fields := layout.1.reset cursor
  have image := layout.mapped fields.1
  rv_block image
  rw [null, ite_eq_left (by decide)]
  exact start _ layout held fields last

end BtcLean.Impl.ISA.RV64.GetOp

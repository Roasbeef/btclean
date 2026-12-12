import BtcLean.Impl.ISA.RV64.Next
import BtcLean.Impl.ISA.Frame
import BtcLean.Impl.ISA.Lookup

/-!
  # The linked RV64 fork tokenizer's width branch

  Follow the initialized pointer and index the table with the byte at
  the represented cursor. The 32-byte record contains a signed width.

  Checked claims:
  * The lookup block reaches the width branch with the selected record
    and Lean token width in registers.
  * On a live cursor, a proof at that branch gives a proof from entry.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView Stopped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The width comparison splits off the one-byte path. The record, cursor,
slice base and length are available to the payload paths. -/
def AtWidth (r : Nat → Word) (m : Memory) (data : Word) (pos size : Nat) (op : UInt8)
    (t : State) : Prop :=
  t.pc = (if OpcodeTable.width op = 1 then btcdRV64NextBase + 128 else btcdRV64NextBase + 198) ∧
  t.mem = m ∧ t.regs 5 = record btcdRV64OpcodesBase op ∧ t.regs 6 = BitVec.ofNat 64 pos ∧
  t.regs 7 = BitVec.ofNat 64 size ∧ t.regs 9 = BitVec.ofNat 64 pos ∧ t.regs 18 = data ∧
  t.regs 19 = OpcodeTable.width op ∧ t.regs 2 = r 2 ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27

/-- Lookup selects the record for the represented script byte and branches
on the width of the corresponding Lean token without writing memory. -/
theorem lookup_selects_width (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase) :
    Arrives ⟨btcdRV64NextBase + 74, r, m⟩ (AtWidth r m data pos bytes.length bytes[pos]) := by
  let op := bytes[pos]
  have slot : btcdRV64NextBase + (74#64 + (0x79e000 + 0x416)) = btcdRV64Slot := by decide
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos lt]
  rv_block mapped
  rw [slot, live.1, cursor_eq view, view.size, ite_eq_right (fun h =>
    Nat.not_le.mpr (in_bounds lt fit) (of_decide_eq_true h))]
  rv_block mapped
  rw [view.basePtr, byte, scale]
  have width := (live.2 op).2.1
  rw [record, BitVec.add_assoc] at width
  rw [width]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have eq : OpcodeTable.width op + (-1) = 0 ↔ OpcodeTable.width op = 1 := by
    rw [BitVec.add_neg_eq_sub, BitVec.sub_eq_iff_eq_add]
    rfl
  by_cases one : OpcodeTable.width op = 1
  · rw [ite_eq_left one, ite_eq_right (fun h => bne_iff_ne.mp h (eq.mpr one))]
    rfl
  · rw [ite_eq_right one, ite_eq_left (bne_iff_ne.mpr (fun h => one (eq.mp h)))]
    rfl

/-- Given an in-range byte, a clear error field and disjoint stack, receiver,
script and tables, a proof at the selected width branch proves the whole call. -/
theorem returns_of_width (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (post : State → Prop)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (active : ¬Stopped m (r 10))
    (cont : ∀ (cur : Nat → Word) (t : State), cur 2 = frame (r 2) → cur 10 = r 10 →
      cur 27 = r 27 → AtWidth cur (advanced r m) data pos bytes.length bytes[pos] t →
      Finishes t post) :
    Finishes ⟨btcdRV64NextBase, r, m⟩ post := by
  apply returns_of_lookup r m post mapped stack code obj aligned (fun h => (active h).elim)
  intro _ cur sp receiver g
  have entry : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have vals : ScriptView (advanced r m) (cur 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
    rw [receiver]
    exact after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur _ data bytes pos lt fit entry vals.1 vals.2
  obtain ⟨before, after, tail, ret⟩ := cont cur t sp receiver g width
  exact ⟨before, after, path.trans tail, ret⟩

end BtcLean.Impl.ISA.RV64.Next

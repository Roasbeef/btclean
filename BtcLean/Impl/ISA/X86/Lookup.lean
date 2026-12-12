import BtcLean.Impl.ISA.X86.Next
import BtcLean.Impl.ISA.Frame
import BtcLean.Impl.ISA.Lookup

/-!
  # The linked x86-64 fork tokenizer's width branch

  Follow the initialized pointer and index the table with the byte at
  the represented cursor. The 32-byte record contains a signed width.

  Checked claims:
  * The lookup block reaches the width branch with the selected record
    and Lean token width in registers.
  * On a live cursor, a proof at that branch gives a proof from entry.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView Stopped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The width comparison splits off the one-byte path. The record, cursor,
slice base and length are available to the payload paths. JLE reuses the
comparison flags and subsequent loads reuse both address registers. -/
def AtWidth (r : Nat → Word) (m : Memory) (fs data : Word) (pos size : Nat)
    (op : UInt8) (t : State) : Prop :=
  t.pc = (if width op = 1 then btcdAMD64NextBase + 104 else btcdAMD64NextBase + 172) ∧
  t.mem = m ∧ t.fsBase = fs ∧ t.regs 7 = record btcdAMD64OpcodesBase op ∧
  t.regs 15 = BitVec.ofNat 64 pos ∧ t.regs 12 = BitVec.ofNat 64 size ∧
  t.regs 13 = ((BitVec.ofNat 64 pos).truncate 32).zeroExtend 64 ∧
  t.regs 1 = data ∧ t.regs 6 = width op ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
  t.regs 0 = r 0 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
  t.flags = .compare true (width op) 1 ∧ t.regs 2 = btcdAMD64OpcodesBase ∧
  t.regs 3 = op.toBitVec.zeroExtend 64 * 32

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

/-- Lookup selects the record for the represented script byte and branches
on the width of the corresponding Lean token without writing memory. -/
theorem lookup_selects_width (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase) :
    Arrives ⟨btcdAMD64NextBase + 48, r, f, m, fs⟩
      (AtWidth r m fs data pos bytes.length bytes[pos]) := by
  let op := bytes[pos]
  have slot : btcdAMD64NextBase + (48#64 + (7#64 + 0x811091)) = btcdAMD64Slot := by decide
  have byte : readLE m (data + BitVec.ofNat 64 pos) 1 = op.toBitVec.zeroExtend 64 := by
    rw [readByte, view.contents pos lt]
  x86_block mapped
  simp only [slot, live.1, zeroAdd, view.size]
  have narrow (x : BitVec 32) : ((x.zeroExtend 64).truncate 32) = x := by
    simp [BitVec.zeroExtend, BitVec.truncate]
  have bound := in_bounds lt fit
  have ne : BitVec.ofNat 64 bytes.length ≠ BitVec.ofNat 64 pos := by
    intro h
    rw [h] at bound
    exact Nat.lt_irrefl _ bound
  rw [narrow, cursor_eq view]
  simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt bound)), Bool.false_or,
    beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  simp only [zeroAdd, addZero, view.basePtr, byte, scale]
  have wd := (live.2 op).2.1
  rw [record, BitVec.add_comm btcdAMD64OpcodesBase, BitVec.add_assoc] at wd
  rw [wd]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    by_cases one : width op = 1
    · rw [ite_eq_left one, ite_eq_right (fun h => h one)]
      rfl
    · rw [ite_eq_right one, ite_eq_left one]
      rfl
  · have low (x : BitVec 32) : ((x.signExtend 64).truncate 32) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
        (by omega : i < 64), decide_true, Bool.true_and, ite_true]
    rw [← cursor_eq view, low]
    rfl

/-- Given an in-range byte, a clear error field and disjoint stack, receiver,
script and tables, a proof at the selected width branch proves the whole call. -/
theorem returns_of_width (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (fit : bytes.length < 2 ^ 64)
    (post : State → Prop)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (active : ¬Stopped m (r 0))
    (cont : ∀ (cur : Nat → Word) (t : State), cur 4 = frame (r 4) → cur 5 = r 4 - 8 →
      cur 0 = r 0 → cur 14 = r 14 → cur 46 = r 46 → cur 47 = r 47 →
      AtWidth cur (advanced r m) fs data pos bytes.length bytes[pos] t →
      Finishes t post) :
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  apply returns_of_lookup r f m fs post mapped stack code obj (fun h => (active h).elim)
  intro _ cur flags sp bp receiver g low high
  have entry : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have vals : ScriptView (advanced r m) (cur 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
    rw [receiver]
    exact after_advance view live obj spill safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur flags _ fs data bytes pos lt fit
    entry vals.1 vals.2
  obtain ⟨before, after, tail, ret⟩ := cont cur t sp bp receiver g low high width
  exact ⟨before, after, path.trans tail, ret⟩

end BtcLean.Impl.ISA.X86.Next

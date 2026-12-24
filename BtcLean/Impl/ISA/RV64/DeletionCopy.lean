import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear

/-!
  # Copying the retained bytes in RV64 findAndDelete

  At the loop head the routine checks its two offsets, saves the output
  header and moves the bytes between the offsets to the end of the output.

  Checked claims:
  * All bounds tests pass for ordered offsets in the script.
  * The move receives the first free output byte, the first pending script
    byte and the number of pending bytes.
  * The saved words are the ones that the next test and the result reload.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (frameStore)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp dst src flag : Word}
  {size cap pos cut len width : Nat}

/-- The five words saved before a copy, in store order. -/
def copySaved (m : Memory) (sp dst flag : Word) (size pos len : Nat) : Memory :=
  let m := storeLE 1 m (sp + 55) flag
  let m := storeLE 8 m (sp + 80) (word pos)
  let m := storeLE 8 m (sp + 64) (word size)
  let m := storeLE 8 m (sp + 104) dst
  storeLE 8 m (sp + 56) (word len)

/-- A cut below the capacity is kept as an offset, and a cut at the capacity
selects offset zero for the empty rest. -/
theorem sliceOffset (order : cut ≤ cap) (fit : cap < 2 ^ 63) :
    word cut &&& (word cut - word cap).sshiftRight 63 = word (if cut < cap then cut else 0) := by
  by_cases lt : cut < cap
  · rw [ite_eq_left lt, slice_mask lt fit]
  obtain rfl : cut = cap := by omega
  rw [ite_eq_right lt, BitVec.sub_self]
  simp [word]

/-- An offset below 2^63 is its own unsigned register value. -/
theorem word_value {n : Nat} (fit : n < 2 ^ 63) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The loop head reaches the move with its three arguments. -/
theorem copyCall (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (read : Span p.readable sp 168)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (posAt : r 5 = word pos) (cutAt : r 6 = word cut) (sizeAt : r 7 = word size)
    (lenAt : r 8 = word len) (flagAt : r 9 = flag) (dstAt : r 10 = dst)
    (capSlot : readLE m (sp + 144) 8 = word cap)
    (srcSlot : readLE m (sp + 128) 8 = src)
    (room : len ≤ cut) (order : cut ≤ pos) (inside : pos ≤ size) (fits : size ≤ cap)
    (fit : cap < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 122, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 212 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = dst + word len ∧
      t.regs 11 = src + word (if cut < cap then cut else 0) ∧
      t.regs 12 = word (pos - cut) ∧
      t.mem = copySaved m sp dst flag size pos (len + (pos - cut))) := by
  have total : word (pos - cut) + word len = word (len + (pos - cut)) := by
    rw [BitVec.add_comm, word, word, ← BitVec.ofNat_add]
  rv_block mapped
  rw [stack, capSlot, posAt]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value fit, word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [posAt, cutAt, ite_eq_right (by
    rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped
  simp only [stack, flagAt]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 1 flag (safe.storeField 55 1 (by decide))
  rv_block saved
  simp only [stack, posAt, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  have kept : readLE (storeLE 8 (storeLE 1 m (sp + 55#64) flag) (sp + 80) (word pos))
      (sp + 128) 8 = src := by
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide), srcSlot]
  rw [stack, kept, posAt, cutAt, word_sub order, lenAt, total, sliceOffset (by omega) fit, sizeAt]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  iterate 3
    rv_block saved
    simp only [stack, store64, dstAt, sizeAt]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, stack, rfl, by simp [put_apply, dstAt, lenAt],
    BitVec.add_comm _ _, rfl, rfl⟩

/-- After the move, the routine reloads the cursor, the flag and both lengths
for the next test. -/
theorem copyReturn (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (widthSlot : readLE m (sp + 160) 8 = word width)
    (sizeSlot : readLE m (sp + 136) 8 = word size)
    (posSlot : readLE m (sp + 80) 8 = word pos) (flagSlot : readLE m (sp + 55) 1 = flag) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 212, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 230 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = word width ∧ t.regs 6 = word size ∧ t.regs 7 = word pos ∧
      t.regs 8 = flag ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, widthSlot, sizeSlot, posSlot, flagSlot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Deletion

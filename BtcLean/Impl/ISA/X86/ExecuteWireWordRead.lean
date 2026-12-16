import BtcLean.Impl.ISA.X86.ExecuteWireHash

/-!
  # The x86-64 outpoint and sequence reads

  Checked claims:
  * Both four-byte reads use a saved input row and checked scratch capacity.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The outpoint and input writers transmit the two 32-bit input fields. -/
def wireWordBase (seq : Bool) : Word :=
  if seq then btcdAMD64WriteTxInBufBase else btcdAMD64WriteOutPointBufBase

/-- The measured text corresponds to the selected input field. -/
def wireWordImage (seq : Bool) : Array (BitVec 8) :=
  if seq then btcdAMD64WriteTxInBuf else btcdAMD64WriteOutPointBuf

/-- The return from the SHA method reaches the corresponding error transfer. -/
def wireWordLink (seq : Bool) : Word :=
  wireWordBase seq + (if seq then 190 else 118)

/-- Both earlier successes select the capacity check and retrieve
the measured input field at offset 32 or 88. The resulting four bytes
are stored through the actual saved scratch pointer. -/
theorem wireWordRead (seq : Bool) {src dst : Word} {value : UInt32}
    (mapped : Mapped (wireWordBase seq) (wireWordImage seq) m)
    (ex : UserSpan p.executable (wireWordBase seq) (wireWordImage seq).size)
    (read : UserSpan p.readable sp (if seq then 144 else 104))
    (row : UserSpan p.readable src 96) (write : UserSpan p.writable dst 4)
    (top : r 4 = sp) (ok : r (if seq then 0 else 3) = 0)
    (capacity : readLE m (sp + if seq then 136 else 96) 8 = 8)
    (input : readLE m (sp + if seq then 112 else 72) 8 = src)
    (buffer : readLE m (sp + if seq then 120 else 80) 8 = dst)
    (field : (readLE m (src + if seq then 88 else 32) 4).truncate 32 = value.toBitVec) :
    CheckedArrives p ⟨wireWordBase seq + (if seq then 135 else 66), r, f, m, fs⟩ (fun t =>
      t.pc = wireWordBase seq + (if seq then 169 else 97) ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = dst ∧ t.regs 7 = 8 ∧
      t.mem = storeLE 4 m dst (value.toBitVec.zeroExtend 64)) := by
  cases seq <;> simp only [wireWordBase, wireWordImage, Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    x86_block mapped
    rw [ok, ite_eq_right (by decide)]
    x86_block mapped
    simp only [top, zeroAdd, capacity]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    x86_block mapped
    simp only [top, zeroAdd, input, field, buffer, addZero]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot row (by decide), Spend.xSlot read (by decide),
      write, by dsimp only; decide, _, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute

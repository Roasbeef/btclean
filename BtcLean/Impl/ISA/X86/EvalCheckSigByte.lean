import BtcLean.Impl.ISA.X86.EvalCheckSigInline

/-!
  # The linked x86-64 scriptCode copy step

  The checked base-version path copies one byte per iteration. The
  source and destination stay fixed while RDX counts the copied bytes.

  Checked claims:
  * The measured 25-byte range enters the copy loop at +488.
  * Each iteration copies its indexed byte and branches on the new count.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

/-- The nonempty script range starts the byte loop with index zero. -/
theorem beginBytes (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (src : r 6 = data) (stop : r 1 = data + 25) :
    CheckedArrives p ⟨base + 469, r, f, m, fs⟩ (fun t =>
      t.pc = base + 488 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧
      t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧ t.regs 6 = data ∧
      t.regs 0 = r 0 ∧ t.regs 2 = 0 ∧ t.regs 7 = 25) := by
  have delta : data + 25 - data = 25 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  rw [src, stop, delta, ite_eq_right (by simp)]
  x86_block code 488
  exact ⟨(ex.2 488 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, src, rfl, rfl, rfl⟩

/-- The linked loop copies the indexed byte into the inline storage.
The last iteration exits at +504 and every other iteration returns to +488. -/
theorem copyByte {i : Nat} (hi : i < 25) (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (src : r 6 = data) (dest : r 0 = slot) (index : r 2 = word i) (count : r 7 = 25)
    (read : UserSpan p.readable data 25) (write : UserSpan p.writable slot 25) :
    CheckedArrives p ⟨base + 488, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if i + 1 = 25 then 504 else 488) ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (slot + word i) (readLE m (data + word i) 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧ t.regs 6 = data ∧
      t.regs 0 = slot ∧ t.regs 2 = word (i + 1) ∧ t.regs 7 = 25) := by
  have safe := (Payload.textAway write ex).storeField i 1 hi
  x86_block code
  simp only [src, dest, index, zeroAdd, addZero]
  refine ⟨read.field i 1 hi, write.field i 1 hi, ?_⟩
  have stored := code.afterStore 1 (readLE m (data + word i) 1) safe
  x86_block stored
  have successor : word i + 1 = word (i + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  rw [count, index, successor]
  have pc : (if (!(25 == word (i + 1))) = true then base + 488 else base + 504) =
      base + (if i + 1 = 25 then 504 else 488) := by
    by_cases h : i + 1 = 25
    · rw [h]; rfl
    have ne : 25#64 ≠ word (i + 1) := by
      intro eq
      have hi' := congrArg BitVec.toNat eq
      simp [word, BitVec.toNat_ofNat] at hi'
      omega
    simp [ne, h]
  change CheckedArrives p ⟨(if (!(25 == word (i + 1))) = true then base + 488
    else base + 504), _, _, _, _⟩ _
  rw [pc]
  have bound : (if i + 1 = 25 then (504 : Word) else 488).toNat <
      coreAMD64EvalCheckSig.size := by split <;> decide +kernel
  have permit := (ex.2 _ bound).1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at permit
  exact ⟨permit, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, src, dest, rfl, count⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig

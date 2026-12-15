import BtcLean.Impl.ISA.X86.EvalCheckerKeyBytes

/-!
  # Copying the measured public key on x86-64

  The checker divides the byte count by eight. Both supported lengths
  leave a trailing byte. REP MOVSQ preserves the flag from the low bit
  test, so the single-byte copy must execute.

  Checked claims:
  * Lengths 33 and 65 select four and eight words respectively.
  * The checked instructions copy the prefix and final byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

variable {src dst : Word} {count : Nat}

/-- The key length leaves one byte after the word copy, with the
destination at offset 80 from the checker stack pointer. -/
theorem keyCount (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (size : r 2 = word (8 * count + 1))
    (valid : count = 4 ∨ count = 8) :
    CheckedArrives p ⟨base + 122, r, f, m, fs⟩ (fun t =>
      t.pc = base + 139 ∧ t.fsBase = fs ∧ t.mem = m ∧
      (t.regs 1).toNat = count ∧ t.regs 0 = 0 ∧ t.flags = .logic false 1 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = sp + 80 ∧ t.regs 15 = sp + 80 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = r 3 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14) := by
  x86_block code 139
  simp only [bp, size, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨(ex.2 139 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, ?_, rfl,
    ?_, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl⟩
  all_goals rcases valid with rfl | rfl <;> rfl

/-- The forward word transfer and final byte store leave the key in
its local buffer and preserve the signature and checker registers. -/
theorem copyKey (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (fromKey : r 6 = src) (toKey : r 7 = dst)
    (words : (r 1).toNat = count) (zero : r 0 = 0)
    (df : (r dfSlot).getLsbD 0 = false)
    (read : UserSpan p.readable src (8 * count + 1))
    (write : UserSpan p.writable dst (8 * count + 1))
    (before : dst.toNat + (8 * count + 1) ≤ src.toNat) :
    CheckedArrives p ⟨base + 139, r, .logic false 1, m, fs⟩ (fun t =>
      t.pc = base + 151 ∧ t.fsBase = fs ∧ t.mem = keyBytes m src dst count ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 3 = r 3 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have rwords : UserSpan p.readable src (8 * count) := by
    simpa using read.field 0 (8 * count) (by omega)
  have wwords : UserSpan p.writable dst (8 * count) := by
    simpa using write.field 0 (8 * count) (by omega)
  have sep : SeparateWords src dst count := ⟨rwords.1, wwords.1, .inr (by omega)⟩
  have last : DisjointRead dst (8 * count) (src + word (8 * count)) 1 := by
    intro j hj
    have h0 : j = 0 := by omega
    have max := read.1
    rw [h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_sub,
      BitVec.toNat_add, word,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * count < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : src.toNat + 8 * count < 2 ^ 64)]
    omega
  x86_block code
  have clear : (⟨base + 139#64, r, .logic false 1, m, fs⟩ : State).directionFlag = false := df
  simp only [fromKey, toKey, words, ite_eq_left (And.intro clear sep)]
  refine ⟨⟨rwords, wwords⟩, ?_⟩
  have copied := (wordsFrame m src dst count).mapped (Payload.textAway wwords ex) code
  x86_block copied
  x86_block copied
  simp only [zero, zeroAdd, addZero]
  rw [wordsFrame m src dst count _ _ last]
  exact ⟨read.field (8 * count) 1 (le_refl _), write.field (8 * count) 1 (le_refl _),
    (ex.2 151 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker

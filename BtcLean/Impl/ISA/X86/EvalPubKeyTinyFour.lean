import BtcLean.Impl.ISA.X86.EvalPubKeyTinyStart
import BtcLean.Impl.ISA.X86.EvalPubKeyTinyStores

/-!
  # Four-byte moves for a short INTEGER

  For these lengths both four-byte loads come from the same field.
  The end-relative second address depends on the measured length.

  Checked claims:
  * Both operands of each store have their exact permissions.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base src dst fs : Word} {n : Nat} {first : Bool}

private theorem dword (m : Memory) (a : Word) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 4)) = readLE m a 4 := by
  simp only [readLE]
  bv_decide

/-- For four to seven bytes the measured path reads two four-byte
words and returns to the parser after their overlapping stores. -/
theorem fourCopy (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (args : NarrowArgs first r src dst n)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable dst n)
    (lo : 4 ≤ n) (hi : n < 8) :
    CheckedArrives p ⟨base + narrowAt first n, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.mem = tinyWords m src dst n ∧ t.fsBase = fs ∧
      NarrowKept first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  obtain ⟨count, source, target⟩ := args
  have rd : UserSpan p.readable src 4 := by simpa using read.field 0 4 (by omega)
  have wr : UserSpan p.writable dst 4 := by simpa using write.field 0 4 (by omega)
  have firstStore := code.afterStore 4 (readLE m src 4) (Payload.textAway wr ex)
  cases first <;>
    simp only [narrowAt, ite_eq_left lo, scanStart, slotEnd,
      Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [source, target, zeroAdd, addZero, BitVec.reduceAdd]
    refine ⟨rd, wr, ?_⟩
    rw [dword]
    x86_block firstStore
    have off : word n + -4 = word (n - 4) := by
      rw [← BitVec.sub_eq_add_neg]
      exact Tokenizer.word_sub lo
    simp only [count, source, target, zeroAdd, BitVec.reduceAdd, off, dword]
    have last := write.field (n - 4) 4 (by omega)
    refine ⟨read.field (n - 4) 4 (by omega), last, ?_⟩
    have secondStore := firstStore.afterStore 4
      (readLE (storeLE 4 m dst (readLE m src 4)) (src + word (n - 4)) 4)
      (Payload.textAway last ex)
    x86_block secondStore
  · exact ⟨(ex.2 848 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey

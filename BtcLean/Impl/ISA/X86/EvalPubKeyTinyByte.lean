import BtcLean.Impl.ISA.X86.EvalPubKeyTinyStart
import BtcLean.Impl.ISA.X86.EvalPubKeyTinyStores

/-!
  # Byte and halfword moves for a short INTEGER

  For a single-byte INTEGER the first store completes the copy.
  Longer fields follow a second branch to the halfword move.

  Checked claims:
  * The tested low byte determines the width and the final destination.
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

/-- For one to three bytes the measured path starts with the first byte.
The two-byte mask controls the final halfword. -/
theorem byteCopy (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (args : NarrowArgs first r src dst n)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable dst n)
    (lo : 0 < n) (hi : n < 4) :
    CheckedArrives p ⟨base + narrowAt first n, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.mem = tinyBytes m src dst n ∧ t.fsBase = fs ∧
      NarrowKept first r t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  obtain ⟨count, source, target⟩ := args
  have rd : UserSpan p.readable src 1 := by simpa using read.field 0 1 (by omega)
  have wr : UserSpan p.writable dst 1 := by simpa using write.field 0 1 (by omega)
  have firstStore := code.afterStore 1 (readLE m src 1) (Payload.textAway wr ex)
  cases first <;>
    simp only [narrowAt, ite_eq_right (Nat.not_le.mpr hi), scanStart, slotEnd,
      Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [count, BitVec.reduceAdd, shortLow (n := n) (by omega)]
    rw [ite_eq_right (by interval_cases n <;> decide)]
    x86_block code
    simp only [source, target, zeroAdd, addZero, BitVec.reduceAdd]
    refine ⟨rd, wr, ?_⟩
    x86_block firstStore
    simp only [count, BitVec.reduceAdd]
    have bits : (!(BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.signExtend 64 (BitVec.truncate 8 (word n) &&& 2))) == 0)) = true ↔
        n ≠ 1 := by interval_cases n <;> decide
    simp only [bits, tinyBytes]
    by_cases oneByte : n = 1
    · rw [ite_eq_right (not_not.mpr oneByte), ite_eq_left oneByte]
      first
        | exact ⟨(ex.2 848 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl⟩
    rw [ite_eq_left oneByte, ite_eq_right oneByte]
    x86_block firstStore
    have off : word n + -2 = word (n - 2) := by
      rw [← BitVec.sub_eq_add_neg]
      exact Tokenizer.word_sub (show 2 ≤ n by omega)
    simp only [count, source, target, zeroAdd, BitVec.reduceAdd, off]
    have last := write.field (n - 2) 2 (by omega)
    refine ⟨read.field (n - 2) 2 (by omega), last, ?_⟩
    have secondStore := firstStore.afterStore 2
      (readLE (storeLE 1 m dst (readLE m src 1)) (src + word (n - 2)) 2)
      (Payload.textAway last ex)
    x86_block secondStore
  · exact ⟨(ex.2 848 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, And.intro rfl rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey

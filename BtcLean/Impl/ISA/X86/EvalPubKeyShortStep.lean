import BtcLean.Impl.ISA.X86.EvalPubKeyShortCursor

/-!
  # The aligned word step in each x86-64 DER copy loop

  The measured count and offset determine the back edge. A completed
  copy continues at the same block as an eight-byte payload.

  Checked claims:
  * Both loops use checked word loads and stores at the active offset.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {old r : Nat → Word}
  {base src dst fs : Word} {first : Bool} {width off : Nat}

/-- One iteration copies its measured word and advances by eight.
The final comparison transfers directly to the following parser block. -/
theorem SlotLoop.step (h : SlotLoop first old src dst width off r)
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (bound : width ≤ 24) (next : off + 8 ≤ width)
    (read : UserSpan p.readable (src + word off) 8)
    (write : UserSpan p.writable (dst + word off) 8) :
    CheckedArrives p ⟨base + slotAt first width off, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotAt first width (off + 8) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (dst + word off) (readLE m (src + word off) 8) ∧
      SlotLoop first old src dst width (off + 8) t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have lt : off < width := by omega
  obtain ⟨count, pos, source, target, kept, args⟩ := h
  have offset := pos lt
  have low := shortLow (n := off) (by omega)
  have advance : word off + 8 = word (off + 8) := (BitVec.ofNat_add _ _).symm
  have after := code.afterStore 8 (readLE m (src + word off) 8) (Payload.textAway write ex)
  cases first <;>
    simp only [scanStart, slotAt, ite_eq_left lt, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [offset, low, source, target, zeroAdd, addZero]
    refine ⟨read, write, ?_⟩
    x86_block after
    simp only [count, BitVec.reduceAdd, advance, shortLow (n := off + 8) (by omega),
      shortLow (n := width) (by omega)]
    by_cases more : off + 8 < width
    · rw [ite_eq_left (by simp [word]; omega), ite_eq_left more]
      refine ⟨?_, _, .refl, rfl, rfl, rfl, count, fun _ => rfl, source, target, kept, args⟩
      first | exact (ex.2 996 (by decide +kernel)).1 | exact (ex.2 921 (by decide +kernel)).1
    rw [ite_eq_right (by simp [word]; omega), ite_eq_right more]
    x86_block after
    refine ⟨?_, _, .refl, rfl, rfl, rfl, count, fun _ => rfl, source, target, kept, args⟩
    first | exact (ex.2 848 (by decide +kernel)).1 | exact (ex.2 750 (by decide +kernel)).1

end BtcLean.Impl.ISA.X86.Eval.PubKey

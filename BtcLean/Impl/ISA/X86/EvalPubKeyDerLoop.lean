import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # The x86-64 parser's first aligned word loop

  The parser copies the last 24 bytes after writing both outer
  words of the first integer. Each step updates eight bytes.

  Checked claims:
  * One checked step of the loop advances the byte count by eight.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word} {n : Nat}

/-- The checked word copy repeats for the first two words, then exits. -/
theorem firstStep (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 1 = data) (dst : r 9 = sp) (count : r 0 = 24)
    (offset : r 2 = word n) (valid : n = 0 ∨ n = 8 ∨ n = 16)
    (read : UserSpan p.readable (data + word n) 8)
    (write : UserSpan p.writable (sp + word n) 8) :
    CheckedArrives p ⟨base + 921, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n = 16 then 939 else 921) ∧
      t.mem = storeLE 8 m (sp + word n) (readLE m (data + word n) 8) ∧ t.fsBase = fs ∧
      t.regs 0 = 24 ∧ t.regs 1 = data ∧ t.regs 2 = word (n + 8) ∧ t.regs 3 = r 3 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 9 = sp ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)) = word n := by
    rcases valid with rfl | rfl | rfl <;> rfl
  x86_block code
  simp only [offset, low, src, dst, zeroAdd, addZero]
  refine ⟨read, write, ?_⟩
  have next := code.afterStore 8 (readLE m (data + word n) 8) (Payload.textAway write ex)
  x86_block next
  simp only [count, BitVec.reduceAdd]
  rcases valid with rfl | rfl | rfl
  all_goals
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
    refine ⟨?_, _, .refl, rfl, rfl, rfl, count, src, rfl,
      rfl, rfl, rfl, rfl, rfl, dst, rfl, rfl, rfl, rfl⟩
    first | exact (ex.2 921 (by decide +kernel)).1 | exact (ex.2 939 (by decide +kernel)).1

end BtcLean.Impl.ISA.X86.Eval.PubKey

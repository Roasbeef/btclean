import BtcLean.Impl.ISA.X86.EvalPubKeyShortCursor

/-!
  # The aligned remainder of the first x86-64 compact copy

  The source and destination advance by the same alignment delta.
  The eight-byte case bypasses the loop. Larger fields require
  one, two or three iterations.

  Checked claims:
  * The loop cursor starts at the computed aligned address.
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
  {base sp fs data : Word} {off n : Nat}

/-- The first aligned destination and its corresponding source have
the same offset within the significant payload. -/
theorem alignWideFirst (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 1 = data) (count : r 2 = word n) (dst : r 8 = sp + word (32 - n))
    (aligned : SlotAligned sp n) (lo : 8 ≤ n) (hi : n ≤ 32) :
    CheckedArrives p ⟨base + 886, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotAt true (n - firstWidth n) 0 ∧ t.mem = m ∧ t.fsBase = fs ∧
      SlotLoop true r (data + word (firstWidth n)) (sp + word (32 - n) + word (firstWidth n))
        (n - firstWidth n) 0 t.regs) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have shift : ∀ dst : Word, dst - (dst + word (firstWidth n)) = -word (firstWidth n) := by
    intro d
    rw [← BitVec.sub_sub]
    simp
  have size : word n + -word (firstWidth n) = word (n - firstWidth n) := by
    rw [← BitVec.sub_eq_add_neg, Tokenizer.word_sub (by unfold firstWidth; omega)]
  unfold SlotAligned at aligned
  x86_block code
  simp only [src, count, dst, BitVec.reduceAdd, zeroAdd, addZero]
  erw [aligned, shift, size]
  rw [show data - -word (firstWidth n) = data + word (firstWidth n) by
    simp]
  rcases wordCounts lo hi with e | e | e | e <;> rw [e]
  · rw [ite_eq_left (by decide)]
    exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      rfl, by simp, rfl, BitVec.add_assoc _ _ _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  all_goals
    rw [ite_eq_right (by decide)]
    x86_block code 921
    exact ⟨(ex.2 921 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      rfl, fun _ => rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey

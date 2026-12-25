import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes
import BtcLean.Impl.ISA.Slices

/-!
  # The copies of the outpoint in the RV64 output lookup

  fetchInputPrevOut passes the outpoint of the input to the fetcher by value.
  It copies the 36 bytes to its frame and from there to the argument area.

  Checked claims:
  * Both copies move all 36 bytes and write to nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {src dst : Word} {n i : Nat}

/-- Storing a loaded word extends the copied prefix by four bytes. -/
theorem word_advance (h : Prefix m heap src dst n i) (apart : DisjointRead dst n src n)
    (small : n < 2 ^ 31) (fits : i + 4 ≤ n) :
    Prefix m (storeLE 4 heap (dst + word i)
      (BitVec.signExtend 64 (BitVec.truncate 32 (readLE heap (src + word i) 4)))) src dst n
        (i + 4) := by
  have place {k : Nat} (lt : k < n) : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  refine ⟨Scan.Framed.write (by rw [place (by omega)]; exact fits) h.1, fun j hj => ?_⟩
  by_cases old : j < i
  · rw [← h.2 j old, storeLE, ite_eq_right]
    have eq : dst + word j - (dst + word i) = word j - word i := by bv_omega
    rw [eq, BitVec.toNat_sub, place (by omega), place (by omega)]
    omega
  obtain ⟨k, rfl, lt⟩ : ∃ k, j = i + k ∧ k < 4 := ⟨j - i, by omega, by omega⟩
  have split (a : Word) : a + word (i + k) = a + word i + word k := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, word, word]
  rw [split dst, split src, storeLE_byte _ _ _ lt (by decide)]
  have same : heap (src + word i + word k) = m (src + word i + word k) := by
    rw [← split]
    exact h.1.byte apart (by omega)
  rw [← same, ← readLE_byte heap (src + word i) (w := 4) (by decide) lt]
  generalize readLE heap (src + word i) 4 = v
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [BitVec.truncate_eq_setWidth]; bv_decide

/-- One load and one store of the copy. -/
theorem transferWord {base pc : Word} {code : Array (BitVec 8)} {post : State → Prop}
    (text : Mapped base code m) (safe : DisjointRead dst n base code.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (lined : src.toNat % 4 = 0 ∧ dst.toNat % 4 = 0)
    (gap : DisjointRead dst n src n) (prior : Prefix m heap src dst n i)
    (small : n < 2 ^ 31) (fits : i + 4 ≤ n) (even : i % 4 = 0)
    (next : ∀ out, Mapped base code out → Prefix m out src dst n (i + 4) →
      CheckedArrives p ⟨pc, r, out⟩ post) :
    DataAccess p.readable (src + word i) 4 ∧ DataAccess p.writable (dst + word i) 4 ∧
    CheckedArrives p ⟨pc, r, storeLE 4 heap (dst + word i)
      (BitVec.signExtend 64 (BitVec.truncate 32 (readLE heap (src + word i) 4)))⟩ post := by
  have copied := word_advance prior gap small fits
  have line {a : Word} (h : a.toNat % 4 = 0) : (a + word i).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  exact ⟨⟨line lined.1, read.field i 4 fits⟩, ⟨line lined.2, write.field i 4 fits⟩,
    next _ (copied.1.mapped safe text) copied⟩

/-- The first copy ends in the frame of the function. -/
theorem copyIn (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (safe : DisjointRead (r 6) 36 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (read : Span p.readable (r 7) 36) (write : Span p.writable (r 6) 36)
    (lined : (r 7).toNat % 4 = 0 ∧ (r 6).toNat % 4 = 0) (gap : DisjointRead (r 6) 36 (r 7) 36) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase + 122, r, m⟩ (fun t =>
      t.pc = btcdRV64FetchInputPrevOutBase + 194 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ Prefix m t.mem (r 7) (r 6) 36 36) := by
  have initial : Prefix m m (r 7) (r 6) 36 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 6)]
  apply transferWord mapped safe read write lined gap initial (by decide) (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 8
    rv_block image
    apply transferWord mapped safe read write lined gap copied (by decide) (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, copied⟩

/-- The second copy ends in the argument area. -/
theorem copyOut (mapped : Mapped btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut m)
    (ex : TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (safe : DisjointRead (r 7) 36 btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
    (read : Span p.readable (r 6) 36) (write : Span p.writable (r 7) 36)
    (lined : (r 6).toNat % 4 = 0 ∧ (r 7).toNat % 4 = 0) (gap : DisjointRead (r 7) 36 (r 6) 36) :
    CheckedArrives p ⟨btcdRV64FetchInputPrevOutBase + 206, r, m⟩ (fun t =>
      t.pc = btcdRV64FetchInputPrevOutBase + 278 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      Prefix m t.mem (r 6) (r 7) 36 36) := by
  have initial : Prefix m m (r 6) (r 7) 36 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 6), ← BitVec.add_zero (r 7)]
  apply transferWord mapped safe read write lined gap initial (by decide) (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 8
    rv_block image
    apply transferWord mapped safe read write lined gap copied (by decide) (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, copied⟩

end BtcLean.Impl.ISA.RV64.FetchPrevOut

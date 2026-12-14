import BtcLean.Impl.ISA.X86.ExecuteConstructorBranch

/-!
  # Verifier records after the two x86-64 copies

  Checked claims:
  * All fourteen words of the lower local record agree with the
    parser's original record, including the final four-byte method.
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

variable {s t u v : State}

variable {src dst : Word}

/-- All fourteen doublewords agree across the transfer. -/
def SameFields (m heap : Memory) (src dst : Word) : Prop :=
  ∀ i, i < 14 → readLE heap (dst + word (8 * i)) 8 = readLE m (src + word (8 * i)) 8

/-- A stored field can be read at its byte offset. -/
theorem SameFields.atOffset {heap : Memory} (h : SameFields m heap src dst)
    (off : Word) (fit : off.toNat < 112 ∧ off.toNat % 8 = 0) :
    readLE heap (dst + off) 8 = readLE m (src + off) 8 := by
  have eq : word (8 * (off.toNat / 8)) = off := by
    rw [show 8 * (off.toNat / 8) = off.toNat by omega, Tokenizer.word]
    simp
  have got := h (off.toNat / 8) (by omega)
  rw [eq] at got
  exact got

/-- The stored method retains its low four bytes, independently of
the contents of the adjacent padding. -/
theorem SameFields.method {heap : Memory} (h : SameFields m heap src dst) :
    (readLE heap (dst + 104) 4).truncate 32 = (readLE m (src + 104) 4).truncate 32 := by
  have low (mem : Memory) (a : Word) :
      (readLE mem a 4).truncate 32 = (readLE mem a 8).truncate 32 := by
    simp only [readLE]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega)
  rw [low, h.atOffset _ (by decide), ← low]

/-- The lower result contains the actual input record. -/
theorem localCopies_same (m : Memory) (sp : Word) :
    SameFields m (localCopies m sp) sp (sp + 168) := by
  intro i hi
  rw [localCopies, copyFields_word _ _ _ i hi, copyFields_word _ _ _ i hi]

/-- Both local copies miss the caller's saved frame pointer and link. -/
theorem localCopies_framed (m : Memory) (sp : Word) :
    Framed m (localCopies m sp) (sp + 168) 224 := by
  intro x n gap
  have upper : DisjointRead (sp + 280) 112 x n := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using! gap.storeField 112 112 (by decide)
  have lower : DisjointRead (sp + 168) 112 x n :=
    fun j hj => le_trans (by decide) (gap j hj)
  exact (copyFields_framed _ _ _ 14 le_rfl _ _ lower).trans
    (copyFields_framed _ _ _ 14 le_rfl _ _ upper)

end BtcLean.Impl.ISA.X86.Execute

import BtcLean.Impl.ISA.X86.ExecuteObjectGroup

/-!
  # The tail of each linked x86-64 verifier copy

  Checked claims:
  * The last two vector transfers copy the final 32 bytes.
  * Appending any disjoint suffix within the frame extends the prefix.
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

variable {src dst site : Word}

/-- The tail ends exactly at the next instruction after the copy region. -/
theorem objectEnd (mapped : Mapped site objectCode m)
    (ex : UserSpan p.executable site objectCode.size)
    (resume : (site + 69).toNat < 2 ^ 47)
    (read : UserSpan p.readable src 32) (write : UserSpan p.writable dst 32)
    (apart : DisjointRead dst 32 src 32) (fromPtr : r 10 = src) (toPtr : r 2 = dst) :
    CheckedArrives p ⟨site + 51, r, f, m, fs⟩ (fun t =>
      t.pc = site + 69 ∧ ObjectRegs r t.regs ∧ t.fsBase = fs ∧
      t.mem = copyFields m src dst 4) := by
  have safe := missesText write ex
  have img : Mapped site objectCode (copyFields m src dst 0) := mapped
  iterate 2
    x86_block img
    simp only [zeroAdd, fromPtr, toPtr, BitVec.reduceAdd]
    apply copyRangeStep (k := 4) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ _ (by decide) (by decide))
    intro img
  exact ⟨resume, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Consecutive groups of transfers read the original source words
when the object ranges are disjoint. -/
theorem copyFields_append (m : Memory) (n k : Nat) (fit : n + k ≤ 36)
    (apart : DisjointRead dst 288 src 288) :
    copyFields (copyFields m src dst n) (src + word (8 * n)) (dst + word (8 * n)) k =
      copyFields m src dst (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same := copyFields_span m src dst n 36 (by omega) (by decide) _ _
      (apart.flip.storeField (8 * (n + k)) 8 (by omega)).flip
    rw [copyFields, ih (by omega), ← Nat.add_assoc, copyFields]
    simp only [BitVec.add_assoc, word, ← BitVec.ofNat_add, ← Nat.mul_add]
    rw [same]

end BtcLean.Impl.ISA.X86.Execute

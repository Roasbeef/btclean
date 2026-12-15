import BtcLean.Impl.ISA.RV64.ExecuteCloneActive
import BtcLean.Impl.ISA.RV64.ExecuteVerifierCopy

/-!
  # Checking the individual record stores

  Checked claims:
  * Each eight-byte transfer stays within its two caller-supplied regions.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {src dst : Word}

/-- A checked word transfer preserves the image for the next pair,
and appends its actual memory read to the prefix of copied words. -/
theorem cloneWord {site : Word} {image : Array (BitVec 8)}
    {pc x z : Word} {n j : Nat} {post : State → Prop}
    (code : Mapped site image (copyVerifier m src dst j))
    (safe : DisjointRead dst n site image.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (load : x = src + word (8 * j)) (save : z = dst + word (8 * j))
    (fits : 8 * j + 8 ≤ n)
    (go : Mapped site image (copyVerifier m src dst (j + 1)) →
      CheckedArrives p ⟨pc, r, copyVerifier m src dst (j + 1)⟩ post) :
    DataAccess p.readable x 8 ∧ DataAccess p.writable z 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 (copyVerifier m src dst j)
        z (readLE (copyVerifier m src dst j) x 8)⟩ post := by
  rw [load, save]
  have le : (word (8 * j)).toNat + 8 ≤ n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  have even : (word (8 * j)).toNat % 8 = 0 := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  exact ⟨Spend.rvSlot read a le (by decide) even, Spend.rvSlot write b le (by decide) even,
    go (code.afterStore 8 _ (safe.storeField _ _ fits))⟩

end BtcLean.Impl.ISA.RV64.Execute

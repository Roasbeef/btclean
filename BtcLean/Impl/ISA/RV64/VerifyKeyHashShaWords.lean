import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaPrologue
import BtcLean.Crypto.Sha256

/-!
  # Checked SHA-256 initialization stores in RV64 Core

  Each word is assembled in an RV64 register and stored as a
  32-bit value. The high bits of that register are immaterial.

  Checked claims:
  * The eight stores agree with the independent initial hash.
  * The guard pointer, receiver and all saved registers survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

/-- The receiver's first eight words are initialized in memory
order with the signed extensions of the specification words. -/
def shaWord (i : Fin 8) : Word :=
  (Sha256.initialHash[i.val]'i.isLt).toBitVec.signExtend 64

/-- Store all eight words in the order used by the context. -/
def shaWords (m : Memory) (ctx : Word) : Memory :=
  let a := storeLE 4 m ctx (shaWord 0)
  let b := storeLE 4 a (ctx + 4) (shaWord 1)
  let c := storeLE 4 b (ctx + 8) (shaWord 2)
  let d := storeLE 4 c (ctx + 12) (shaWord 3)
  let e := storeLE 4 d (ctx + 16) (shaWord 4)
  let f := storeLE 4 e (ctx + 20) (shaWord 5)
  let g := storeLE 4 f (ctx + 24) (shaWord 6)
  storeLE 4 g (ctx + 28) (shaWord 7)

/-- The constructor writes the eight initial words to any receiver
with aligned writable slots. It preserves every register except x15. -/
theorem shaStoresAt {ctx : Word}
    (mapped : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor m)
    (ex : TextAccess permissions coreRV64Sha256CtorBase coreRV64Sha256Ctor.size)
    (receiver : r 10 = ctx)
    (room : ∀ off : Word, off ∈ [0, 4, 8, 12, 16, 20, 24, 28] →
      DataAccess permissions.writable (ctx + off) 4) :
    CheckedArrives permissions ⟨coreRV64Sha256CtorBase + 14, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256CtorBase + 96 ∧
      (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = shaWords m (r 10)) := by
  iterate 8
    rv_window mapped ex
    refine resumeStore ex ?_ mapped ?_
    · rw [receiver]
      first | (apply room; decide) | simpa using room 0 (by decide)
    clear mapped
    intro mapped
  refine ⟨_, .refl, rfl, ?_, ?_⟩
  · intro j hj
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, ite_eq_right hj]
  rfl

/-- The constructor reaches the link save after writing all eight
initial words, without changing the pointer in x14 or the link. -/
theorem shaStores (mapped : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor m)
    (ex : TextAccess permissions coreRV64Sha256CtorBase coreRV64Sha256Ctor.size)
    (receiver : r 10 = child sp + 1352) :
    CheckedArrives permissions ⟨coreRV64Sha256CtorBase + 14, r, m⟩ (fun t =>
      t.pc = coreRV64Sha256CtorBase + 96 ∧
      (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = shaWords m (r 10)) := by
  apply shaStoresAt mapped ex receiver
  intro off member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, writable (by decide) (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

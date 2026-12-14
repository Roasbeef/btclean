import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemdPrologue

/-!
  # Checked RIPEMD-160 initialization stores in RV64 Core

  Each word is assembled in an RV64 register and stored as a
  32-bit value. The high bits of that register are immaterial.

  Checked claims:
  * The five stores agree with the independent initial hash.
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

/-- The receiver's first five words are initialized in memory
order with the signed extensions of the specification words. -/
def ripemdWord (i : Fin 5) : Word :=
  (Ripemd160.initialHash[i.val]'i.isLt).toBitVec.signExtend 64

/-- Store all five words in the order used by the context. -/
def ripemdWords (m : Memory) (ctx : Word) : Memory :=
  let a := storeLE 4 m ctx (ripemdWord 0)
  let b := storeLE 4 a (ctx + 4) (ripemdWord 1)
  let c := storeLE 4 b (ctx + 8) (ripemdWord 2)
  let d := storeLE 4 c (ctx + 12) (ripemdWord 3)
  storeLE 4 d (ctx + 16) (ripemdWord 4)

/-- The constructor reaches the link save after writing all five
initial words, without changing the pointer in x14 or the link. -/
theorem ripemdStores (mapped : Text.Mapped coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor m)
    (ex : TextAccess permissions coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor.size)
    (receiver : r 10 = child sp + 1152) :
    CheckedArrives permissions ⟨coreRV64Ripemd160CtorBase + 14, r, m⟩ (fun t =>
      t.pc = coreRV64Ripemd160CtorBase + 66 ∧
      (∀ j, j ≠ 15 → t.regs j = r j) ∧ t.mem = ripemdWords m (r 10)) := by
  iterate 5
    rv_window mapped ex
    refine resumeStore ex (by rw [receiver]; exact ⟨by decide, writable (by decide) (by decide)⟩)
      mapped ?_
    clear mapped
    intro mapped
  refine ⟨_, .refl, rfl, ?_, ?_⟩
  · intro j hj
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, ite_eq_right hj]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

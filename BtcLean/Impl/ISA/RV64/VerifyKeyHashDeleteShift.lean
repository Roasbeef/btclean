import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCopyRegs

/-!
  # Inline insertion in the signature deletion loop

  Each retained range is appended to the local result. Even when the
  range is empty, the code still calls the linked memory move stub.

  Checked claims:
  * The computed width is the cursor difference, and no old suffix moves.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open BtcLean.Impl.ISA.SpendImages

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The prevector insertion computes the uncopied byte count and
passes a zero length for the suffix at the current end. -/
theorem deleteShift
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : DeleteRegs r q (lockAt idx) len removed)
    (localAt : DeleteLocals m (lockAt (idx + n)) len) (fit : len + n ≤ 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 114, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 164 ∧
      CopyRegs r t.regs idx len n removed ∧ t.regs 10 = resultAt (len + n) ∧
      t.regs 11 = resultAt len ∧ t.regs 12 = 0 ∧ t.mem = m) := by
  have top := regs.1.1
  obtain ⟨_, dst, it, _⟩ := localAt
  have held := regs
  obtain ⟨_, pos, _, cap, old, _⟩ := held
  have diff : lockAt (idx + n) - lockAt idx = word n := by
    rw [lockAt_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have sum : word n + word len = word (len + n) := by
    rw [BitVec.add_comm]
    exact (BitVec.ofNat_add _ _).symm
  have count : (word (len + n)).toNat = len + n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_window mapped ex
  rw [top, it, pos, diff, old, sum, cap,
    Tokenizer.extend_small (by omega : len + n < 2 ^ 31), count,
    show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  refine ⟨access (by decide), ?_⟩
  rv_window mapped ex
  rw [top, dst, old, growthLow (by omega : len ≤ 784),
    Tokenizer.extend_small (by omega : n < 2 ^ 31), resultAt_add,
    ← BitVec.add_assoc _ (word len) (word n)]
  refine ⟨access (by decide), _, .refl, rfl, rfl, ⟨regs.keep ?_, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

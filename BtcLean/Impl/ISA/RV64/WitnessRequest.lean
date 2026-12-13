import BtcLean.Impl.ISA.RV64.WitnessCopied
import BtcLean.Impl.ISA.RV64.Guard
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The linked RV64 witness allocation request

  Core computes the program size from two pointers and clears the
  temporary header. A valid witness program has two to forty bytes.

  Checked claims:
  * The signed and zero size checks both fall through.
  * The call reaches the pinned operator new with the exact size.
  * The saved source, length and vector arguments survive the call setup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

open BtcLean.Impl.ISA.TokenizerImages

variable {src : Word} {n : Nat}

/-- The linked call reaches operator new at the witness helper's bias. -/
theorem newAddress (bias : Word) :
    bias + coreRV64IsWitnessProgramBase + 0x204cca = bias + coreRV64OperatorNewBase := by
  rw [BitVec.add_assoc]
  rfl

/-- For a valid program range the request passes the exact positive
length to operator new and preserves the source in saved registers. -/
theorem request (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (safe : DisjointRead sp 24 base coreRV64IsWitnessProgram.size)
    (write : Span p.writable sp 24) (aligned : sp.toNat % 8 = 0)
    (live : Live r regs sp guard) (vec : regs 9 = r 12)
    (start : regs 18 = src) (last : regs 21 = src + word n)
    (pos : 0 < n) (high : n ≤ 40) :
    CheckedArrives p ⟨base + 216, regs, m⟩ (fun t =>
      t.pc = base + 0x204cca ∧ t.regs 1 = base + 248 ∧ t.regs 10 = word n ∧
      Pending r t.regs sp guard src n ∧ Framed m t.mem sp 24) := by
  have one := mapped.afterStore (a := sp) 8 0 (Output.narrow safe (by decide))
  have two := mapped_store (off := 8) (n := 8) (v := 0) safe (by decide) one
  have three := mapped_store (off := 16) (n := 8) (v := 0) safe (by decide) two
  have slot : DataAccess p.writable sp 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  have ne : word n ≠ 0 := by
    rw [Ne, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.ne_of_gt pos
  rv_block mapped
  rw [live.1, last, start, BitVec.add_comm src, BitVec.add_sub_cancel]
  refine ⟨slot, ?_⟩
  rv_block one
  rw [live.1]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block two
  rw [live.1]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block three
  rw [Tokenizer.extend_small (by omega), Tokenizer.word_signed (by omega),
    ite_eq_right (by simp)]
  rv_block three
  rw [ite_eq_right (by simpa using ne)]
  rv_block three
  refine ⟨_, .refl, ?_, rfl, rfl, ?_, Output.install_frame m sp 0 0⟩
  · exact Guard.aligned_add ex.1 (by decide)
  · simp (config := { decide := true }) only [Pending, Live, put_apply, ↓reduceIte]
    exact ⟨live, vec, start, trivial, trivial, last⟩

end BtcLean.Impl.ISA.RV64.Verify.Witness

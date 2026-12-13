import BtcLean.Impl.ISA.RV64.WitnessDecision

/-!
  # Locating the witness program after the version store

  The linked helper stores the decoded version, reads the size again
  and skips the first two bytes to locate the program. It uses the
  original object for the inline case and a pointer otherwise.

  Checked claims:
  * The version store uses the caller's output argument.
  * Both storage layouts select exactly the original program range.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {n k : Nat}

private theorem clear (n : Nat) (fit : n < 2 ^ 32) :
    ((word n <<< 32) >>> 32) = word n := by
  have eq (x : Word) : ((x <<< 32) >>> 32) = Core.Count.zx x := by
    unfold Core.Count.zx
    bv_decide
  rw [eq, Core.Count.zeroWord fit]

private theorem advance (data : Word) (n : Nat) :
    data + word (n + 2) = data + (2 + word n) := by
  rw [Nat.add_comm n, word, BitVec.ofNat_add]
  rfl

/-- The linked version store and size reload identify the original
program after the two header bytes on either storage layout. -/
theorem select (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (safe : DisjointRead (r 11) 4 base coreRV64IsWitnessProgram.size)
    (write : DataAccess p.writable (r 11) 4)
    (gap : DisjointRead (r 11) 4 (r 10) 32)
    (args : Args r regs) (live : Live r regs sp guard) (value : regs 13 = word k)
    (size : DataAccess p.readable (r 10 + 28) 4) (access : DataAccess p.readable (r 10) 8)
    (layout : Storage m (r 10) data (n + 2)) (bound : n ≤ 40) :
    CheckedArrives p ⟨base + 194, regs, m⟩ (fun t =>
      t.pc = base + 216 ∧ t.mem = storeLE 4 m (r 11) (word k) ∧
      t.regs 18 = data + 2 ∧ t.regs 21 = data + 2 + word n ∧
      t.regs 9 = r 12 ∧ Live r t.regs sp guard) := by
  obtain ⟨obj, version, vec⟩ := args
  have now := mapped.afterStore (a := r 11) 4 (word k) safe
  rv_block mapped
  rw [version, value]
  refine ⟨write, ?_⟩
  rv_block now
  rw [obj]
  refine ⟨size, ?_⟩
  erw [(gap.field 28 4 (by decide)).read_store]
  rcases layout with ⟨raw, len, addr⟩ | ⟨raw, ptr⟩
  · have small : ¬ (28 : Word).toNat < (word (n + 2)).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact not_lt.mpr len
    erw [raw]
    rw [Tokenizer.extend_small (by omega), ite_eq_right (by simpa using small)]
    rv_block now 216
    rw [obj, addr, clear _ (by omega), advance data n]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, vec, ?_⟩
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live
  · have away : DisjointRead (r 11) 4 (r 10) 8 := by simpa using gap.field 0 8 (by decide)
    obtain ⟨large, len⟩ := Core.Count.externalS (n := n + 2) (by omega)
    erw [raw]
    rw [ite_eq_left (by simpa only [decide_eq_true_eq] using large)]
    rv_block now
    rw [obj, away.read_store, ptr]
    refine ⟨access, ?_⟩
    simp only [len, advance data n]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, vec, ?_⟩
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live

end BtcLean.Impl.ISA.RV64.Verify.Witness

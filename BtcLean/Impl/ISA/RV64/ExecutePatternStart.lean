import BtcLean.Impl.ISA.RV64.ExecuteRemovalEncoding

/-!
  # The three linked pushEncoding branches on RV64

  Checked claims:
  * A complete signature of length at most 520 reaches one of
    three allocation sites selected by the signed comparisons.
  * The link, payload pointer and length are spilled in order.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

/-- The first allocation instruction depends on the payload length. -/
def patternSite (n : Nat) : Word :=
  if n ≤ 75 then 224 else if n ≤ 255 then 182 else 66

/-- The encoder spills the original pointer and length after saving its link. -/
def patternSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 104) (r 11)
  storeLE 8 m (sp + 96) (r 10)

/-- The checked stack guard and signed thresholds reach the exact
allocation site for all three supported script push widths. -/
theorem patternStart (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (safe : DisjointRead sp 112 btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (write : Span p.writable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 88) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (len : r 11 = word n) (limit : n ≤ 520) :
    CheckedArrives p ⟨btcdRV64PushEncodingBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PushEncodingBase + patternSite n ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 11 = word n ∧
      t.mem = patternSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  iterate 2
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  have signed := word_signed (n := n) (by omega)
  by_cases short : n ≤ 75
  · rw [ite_eq_left (by rw [len, signed]; change decide ((n : Int) < 76) = true; simp; omega)]
    refine ⟨_, .refl, ?_, BitVec.add_zero _, rfl, len, rfl⟩
    rw [patternSite, ite_eq_left short]
    rfl
  rw [ite_eq_right (by rw [len, signed]; change ¬decide ((n : Int) < 76) = true; simp; omega)]
  rv_block saved
  by_cases mid : n ≤ 255
  · rw [ite_eq_left (by rw [len, signed]; change decide ((n : Int) ≤ 255) = true; simp; omega)]
    refine ⟨_, .refl, ?_, BitVec.add_zero _, rfl, len, rfl⟩
    rw [patternSite, ite_eq_right short, ite_eq_left mid]
    rfl
  rw [ite_eq_right (by rw [len, signed]; change ¬decide ((n : Int) ≤ 255) = true; simp; omega)]
  rv_block saved
  rw [ite_eq_right (by rw [len, signed]; change ¬decide (65535 < (n : Int)) = true; simp; omega)]
  refine ⟨_, .refl, ?_, BitVec.add_zero _, rfl, len, rfl⟩
  rw [patternSite, ite_eq_right short, ite_eq_right mid]
  rfl

/-- The caller's untouched bytes retain their values outside the 112-byte area. -/
theorem patternSaved_frame : Framed m (patternSaved m sp r) sp 112 := by
  unfold patternSaved
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute

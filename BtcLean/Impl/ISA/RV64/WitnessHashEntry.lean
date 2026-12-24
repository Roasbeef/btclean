import BtcLean.Impl.ISA.RV64.WitnessHashFramed
import BtcLean.Impl.ISA.RV64.WitnessHashCall
import BtcLean.Impl.ISA.RV64.WitnessHashOperands
import BtcLean.Impl.ISA.Core.VectorCount

/-!
  # The entry of an RV64 version-zero SignatureHash call

  The prologue saves the caller's registers between the first loads of
  the transaction header. Two branches then test the input index and
  the signature version.

  Checked claims:
  * An index of an existing input and version one reach the BIP143
    block with every argument in its callee-saved register.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536



variable {p : Permissions} {sp tx cell : Word} {m : Memory} {r : Nat → Word} {i n : Nat}

/-- A frame store leaves a caller word unchanged. -/
theorem skip {a : Word} {k : Nat} (h : Foreign p sp a k) {heap : Memory} {o v : Word}
    (fit : (o - below.1).toNat + 8 ≤ 4928) :
    readLE (storeLE 8 heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, 8)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, 8) (by simp [spots])) heap v

/-- The prologue and the two tests reach the BIP143 block. -/
theorem enter (env : Env p sp m) (top : r 2 = sp + 832#64) (body : r 12 = tx)
    (index : (r 13).truncate 32 = BitVec.ofNat 32 i) (version : r 16 = 1)
    (first : Foreign p sp tx 8) (last : Foreign p sp (tx + 8#64) 8) (even : tx.toNat % 8 = 0)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n)
    (factor : Foreign p sp coreRV64InverseThirteenBase 8)
    (inverse : readLE m coreRV64InverseThirteenBase 8 = 5675921253449092805)
    (got : Foreign p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guard : Foreign p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 942#64 ∧ t.regs 2 = sp ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 8 = r 11 ∧ t.regs 9 = word i ∧ t.regs 19 = r 15 ∧ t.regs 21 = tx ∧
      t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.regs 17 = r 17) := by
  have code : Mapped here coreRV64SignatureHash m := env.text.1
  have ex := env.text.2
  have number : ((r 13) <<< 32) >>> 32 = word i := by
    have low : ((r 13) <<< 32) >>> 32 = ((r 13).truncate 32).zeroExtend 64 := by bv_decide
    rw [low, index]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  rv_window code ex
  rv_frame env code ex with [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp only [body]
  refine ⟨⟨even, first.1⟩, last.word even (by decide), ?_⟩
  have second : Foreign p sp (tx + 8) 8 := last
  replace gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n := gap
  replace factor : Foreign p sp (here + 2794046#64) 8 := factor
  replace inverse : readLE m (here + 2794046#64) 8 = 5675921253449092805 := inverse
  replace got : Foreign p sp (here + (7028788#64 + -1934)) 8 := got
  replace link : readLE m (here + (7028788#64 + -1934)) 8 = cell := link
  simp (disch := decide) only [skip first, skip second]
  rv_frame env code ex with [BitVec.add_assoc]
  simp (disch := decide) only [skip factor, inverse]
  refine ⟨⟨by decide, factor.1⟩, ?_⟩
  rv_frame env code ex with [BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_frame env code ex with [BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := decide) only [skip guard]
  refine ⟨⟨round, guard.1⟩, ?_⟩
  rv_frame env code ex with [BitVec.add_assoc, BitVec.reduceAdd]
  have miss : ¬ (word n).toNat ≤ (word i).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rw [Core.VectorCount.inputs gap small, number, ite_eq_right (by simpa using miss)]
  rv_window code ex
  simp only [version, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, rfl, shape, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash

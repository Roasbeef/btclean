import BtcLean.Impl.ISA.RV64.CoreLegacyOutput
import BtcLean.Impl.ISA.RV64.WitnessHashEntry

/-!
  # The entry of RV64 SignatureHash for a legacy signature

  The prologue is shared with the witness hash. The version selects the
  legacy path. SINGLE without an output at the index takes the constant
  result.

  Checked claims:
  * The prologue saves the caller's registers and loads the arguments.
  * The branch to the constant result is taken in the right case only.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (isSingle)
open CoreSha (Service library saved)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx script dst cell : Word} {m : Memory} {r a : Nat → Word}
  {i n : Nat}
  {method : UInt8}

/-- The registers after the prologue. -/
structure Entered (sp tx script dst : Word) (i : Nat) (r g : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : g 2 = sp
  /-- The global pointer. -/
  gp : g 3 = r 3
  /-- The thread pointer. -/
  tp : g 4 = r 4
  /-- The script object. -/
  script : g 8 = script
  /-- The signed position. -/
  index : g 9 = word i
  /-- The result pointer is still an argument. -/
  dst : g 10 = dst
  /-- The multiplier for the input count. -/
  factor : g 18 = 5675921253449092805
  /-- The transaction. -/
  tx : g 21 = tx
  /-- The signed position as passed. -/
  signed : g 27 = word i

/-- The prologue and the two tests reach the legacy path. -/
theorem enter (env : Env p sp m) (top : r 2 = sp + 832#64) (body : r 12 = tx)
    (index : r 13 = word i) (version : r 16 = 0)
    (first : Foreign p sp tx 8) (last : Foreign p sp (tx + 8#64) 8) (even : tx.toNat % 8 = 0)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n)
    (factor : Foreign p sp coreRV64InverseThirteenBase 8)
    (inverse : readLE m coreRV64InverseThirteenBase 8 = 5675921253449092805)
    (got : Foreign p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guard : Foreign p sp cell 8) (round : cell.toNat % 8 = 0) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 124#64 ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      Entered sp tx (r 11) (r 10) i r t.regs) := by
  have code : Mapped here coreRV64SignatureHash m := env.text.1
  have ex := env.text.2
  have number : word i <<< 32 >>> 32 = word i := CoreSpend.shifts (by omega)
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
  rw [Core.VectorCount.inputs gap small, index, number, ite_eq_right (by simpa using miss)]
  rv_window code ex
  rw [version, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, rfl, ⟨shape, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The base type is stored. SINGLE compares the position with the number
of outputs. -/
theorem kindSite (env : Env p sp m) (live : Entered sp tx script dst i a r)
    (full : readLE m (sp + 48#64) 8 = fullWord method)
    (first : DataAccess p.readable (tx + 24#64) 8) (last : DataAccess p.readable (tx + 32#64) 8)
    (away : ∀ v, readLE (storeLE 8 m (sp + 8#64) v) (tx + 24#64) 8 = readLE m (tx + 24#64) 8 ∧
      readLE (storeLE 8 m (sp + 8#64) v) (tx + 32#64) 8 = readLE m (tx + 32#64) 8 ∧
      readLE (storeLE 8 m (sp + 8#64) v) coreRV64InverseFiveBase 8 = 14757395258967641293)
    (gap : (readLE m (tx + 32#64) 8).toNat = (readLE m (tx + 24#64) 8).toNat + 40 * n)
    (count : n ≤ 2 ^ 17) (small : i < 2 ^ 32)
    (cell : DataAccess p.readable coreRV64InverseFiveBase 8) :
    CheckedArrives p ⟨here + 124, r, m⟩ (fun t =>
      t.pc = here + (if isSingle method.toUInt32 = true ∧ n ≤ i then 1278 else 166) ∧
      t.mem = storeLE 8 m (sp + 8#64) (fullWord method &&& 31#64) ∧
      Entered sp tx script dst i a t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r21 := live.tx
  have r9 := live.index
  obtain ⟨away1, away2, away3⟩ := away (fullWord method &&& 31#64)
  have total : (readLE m (tx + 32#64) 8 + -readLE m (tx + 24#64) 8).sshiftRight 3 *
      14757395258967641293#64 = word n := by
    rw [← BitVec.sub_eq_add_neg]
    exact Core.VectorCount.outputs gap count
  have vi := X86.Counts.value (n := i) (by omega)
  have vn := X86.Counts.value (n := n) (by omega)
  change DataAccess p.readable (here + 2765510#64) 8 at cell
  change readLE _ (here + 2765510#64) 8 = _ at away3
  cases single : isSingle method.toUInt32 with
  | true =>
    have kind := eq_of_beq ((single_test method).trans single)
    rw [kind] at away1 away2 away3
    simp only [true_and]
    by_cases miss : n ≤ i
    · rw [ite_eq_left miss]
      rv_steps 3 linked ex room [top, r21, r9, full, kind, (by decide : (3#64 != 3#64) = false),
        away1, away2, away3, total, vi, vn, miss] 166 1278
      exact ⟨_, .refl, rfl, rfl, ⟨top, live.gp, live.tp, live.script, r9, live.dst, live.factor,
        r21, live.signed⟩⟩
    · rw [ite_eq_right miss]
      rv_steps 3 linked ex room [top, r21, r9, full, kind, (by decide : (3#64 != 3#64) = false),
        away1, away2, away3, total, vi, vn, miss] 166 1278
      exact ⟨_, .refl, rfl, rfl, ⟨top, live.gp, live.tp, live.script, r9, live.dst, live.factor,
        r21, live.signed⟩⟩
  | false =>
    have kind : (fullWord method &&& 31#64 != 3#64) = true := by
      rw [bne, single_test method, single]
      rfl
    rw [ite_eq_right (by simp)]
    rv_steps 2 linked ex room [top, full, kind] 166 1278
    exact ⟨_, .refl, rfl, rfl, ⟨top, live.gp, live.tp, live.script, r9, live.dst, live.factor,
      r21, live.signed⟩⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy

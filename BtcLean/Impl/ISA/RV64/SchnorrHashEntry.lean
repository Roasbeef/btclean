import BtcLean.Impl.ISA.Core.VectorCount
import BtcLean.Impl.ISA.RV64.SchnorrHashFrame

/-!
  # The entry of RV64 SignatureHashSchnorr

  The prologue saves the caller's registers. The code then tests the
  signature version, the input index and the two bytes that tell that the
  caller's hashes are ready.

  Checked claims:
  * With a Taproot version, the index of an input and both bytes set, the
    routine goes on with every argument in its callee-saved register.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (below)
open Hasher
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx cell cache : Word} {m : Memory} {r : Nat → Word} {i n : Nat}
  {leaf : Bool}

/-- A frame store leaves a caller word unchanged. -/
theorem skip {a : Word} {k : Nat} (h : Foreign routine p sp a k) {heap : Memory} {o v : Word}
    (fit : (o - below.1).toNat + 8 ≤ 4544) :
    readLE (storeLE 8 heap (sp + o) v) a k = readLE heap a k := by
  have clear := h.2.clear (os := [(o, 8)]) (by simpa [StackBlock.Within] using fit)
  exact DisjointRead.read_store (clear (sp + o, 8) (by simp [spots])) heap v

/-- The index of an existing input and the two bytes pass their tests. -/
private theorem tests (env : Env routine p sp m) (body : r 8 = tx) (prepared : r 18 = cache)
    (index : (r 22).truncate 32 = BitVec.ofNat 32 i)
    (first : DataAccess p.readable tx 8) (last : DataAccess p.readable (tx + 8#64) 8)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n)
    (factor : DataAccess p.readable coreRV64InverseThirteenBase 8)
    (inverse : readLE m coreRV64InverseThirteenBase 8 = 5675921253449092805)
    (one : DataAccess p.readable (cache + 160#64) 1) (ready : readLE m (cache + 160#64) 1 = 1)
    (two : DataAccess p.readable (cache + 288#64) 1)
    (spent : readLE m (cache + 288#64) 1 = 1) :
    CheckedArrives p ⟨here + 72#64, r, m⟩ (fun t => t.pc = here + 180#64 ∧ t.mem = m ∧
      t.regs 26 = word i ∧ ∀ j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 25], t.regs j = r j) := by
  have code : Mapped here coreRV64SignatureHashSchnorr m := env.text.1
  have ex := env.text.2
  have number : ((r 22) <<< 32) >>> 32 = word i := by
    have low : ((r 22) <<< 32) >>> 32 = ((r 22).truncate 32).zeroExtend 64 := by bv_decide
    rw [low, index]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have miss : ¬ (word n).toNat ≤ (word i).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  replace gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n := gap
  replace ready : readLE m (cache + 160) 1 = 1 := ready
  replace spent : readLE m (cache + 288) 1 = 1 := spent
  replace factor : DataAccess p.readable (here + 2798400#64) 8 := factor
  replace inverse : readLE m (here + 2798400#64) 8 = 5675921253449092805 := inverse
  rv_window code ex
  simp only [body]
  refine ⟨first, last, factor, ?_⟩
  rw [inverse, Core.VectorCount.inputs gap small, number, ite_eq_right (by simpa using miss)]
  rv_window code ex
  simp only [prepared, ready]
  refine ⟨one, ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  simp only [prepared, spent]
  refine ⟨two, _, .refl, ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' constructor

/-- The prologue and the tests reach the copy of the tagged context. -/
theorem enter (env : Env routine p sp m) (top : r 2 = sp + 448#64) (body : r 12 = tx)
    (index : (r 13).truncate 32 = BitVec.ofNat 32 i) (version : r 15 = if leaf then 3 else 2)
    (prepared : r 16 = cache)
    (first : Foreign routine p sp tx 8) (last : Foreign routine p sp (tx + 8#64) 8)
    (even : tx.toNat % 8 = 0)
    (gap : (readLE m (tx + 8#64) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n)
    (factor : Foreign routine p sp coreRV64InverseThirteenBase 8)
    (inverse : readLE m coreRV64InverseThirteenBase 8 = 5675921253449092805)
    (got : Foreign routine p sp 0xd04a98 8) (link : readLE m 0xd04a98 8 = cell)
    (guard : Foreign routine p sp cell 8) (round : cell.toNat % 8 = 0)
    (one : Foreign routine p sp (cache + 160#64) 1) (ready : readLE m (cache + 160#64) 1 = 1)
    (two : Foreign routine p sp (cache + 288#64) 1) (spent : readLE m (cache + 288#64) 1 = 1) :
    CheckedArrives p ⟨here, r, m⟩ (fun t =>
      t.pc = here + 180#64 ∧ t.regs 2 = sp ∧ t.mem = framed m sp (readLE m cell 8) r ∧
      t.regs 8 = tx ∧ t.regs 9 = r 15 ∧ t.regs 18 = cache ∧ t.regs 19 = r 11 ∧
      t.regs 20 = r 10 ∧ t.regs 21 = r 14 ∧ t.regs 22 = r 13 ∧ t.regs 23 = cell ∧
      t.regs 25 = (if leaf then 1 else 0) ∧ t.regs 26 = word i ∧
      t.regs 3 = r 3 ∧ t.regs 4 = r 4) := by
  have code : Mapped here coreRV64SignatureHashSchnorr m := env.text.1
  have ex := env.text.2
  have in0 : Within routine [(0#64, 448)] := by decide
  have done := framed_changes m sp (readLE m cell 8) r
  have env' := env.within done in0
  have keep {a : Word} {k : Nat} (h : Foreign routine p sp a k) := h.keep done in0
  have shape : sp + 0#64 = sp := BitVec.add_zero sp
  replace got : Foreign routine p sp (here + (7032836#64 + -1628)) 8 := got
  replace link : readLE m (here + (7032836#64 + -1628)) 8 = cell := link
  have rest (q : Nat → Word) (h2 : q 2 = sp) (h3 : q 3 = r 3) (h4 : q 4 = r 4) (h8 : q 8 = r 12)
      (h9 : q 9 = r 15) (h18 : q 18 = r 16) (h19 : q 19 = r 11) (h20 : q 20 = r 10)
      (h21 : q 21 = r 14) (h22 : q 22 = r 13) (h23 : q 23 = cell)
      (h25 : q 25 = if leaf then 1 else 0) :
      CheckedArrives p ⟨here + 72#64, q, framed m sp (readLE m cell 8) r⟩ (fun t =>
        t.pc = here + 180#64 ∧ t.regs 2 = sp ∧ t.mem = framed m sp (readLE m cell 8) r ∧
        t.regs 8 = tx ∧ t.regs 9 = r 15 ∧ t.regs 18 = cache ∧ t.regs 19 = r 11 ∧
        t.regs 20 = r 10 ∧ t.regs 21 = r 14 ∧ t.regs 22 = r 13 ∧ t.regs 23 = cell ∧
        t.regs 25 = (if leaf then 1 else 0) ∧ t.regs 26 = word i ∧
        t.regs 3 = r 3 ∧ t.regs 4 = r 4) := by
    obtain ⟨t, path, pc, mem, idx, regs⟩ := tests (r := q) env' (h8.trans body)
      (h18.trans prepared) (h22 ▸ index) ⟨even, first.1⟩
      (last.load even (by decide))
      (by rw [keep first, keep last]; exact gap) small valid ⟨by decide, factor.1⟩
      ((keep factor).trans inverse) ⟨Nat.mod_one _, one.1⟩ ((keep one).trans ready)
      ⟨Nat.mod_one _, two.1⟩ ((keep two).trans spent)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at regs
    obtain ⟨a2, a3, a4, a8, a9, a18, a19, a20, a21, a22, a23, a25⟩ := regs
    exact ⟨t, path, pc, a2.trans h2, mem, a8.trans (h8.trans body), a9.trans h9,
      a18.trans (h18.trans prepared), a19.trans h19, a20.trans h20, a21.trans h21,
      a22.trans h22, a23.trans h23, a25.trans h25, idx, a3.trans h3, a4.trans h4⟩
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip got, link]
  refine ⟨⟨by decide, got.1⟩, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  simp (disch := decide) only [skip guard]
  refine ⟨⟨round, guard.1⟩, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have key : (r 15 == 2) = !leaf := by rw [version]; cases leaf <;> decide
  have script : (r 15 != 3) = !leaf := by rw [version]; cases leaf <;> decide
  rw [key]
  cases leaf
  · simp only [Bool.not_false, ↓reduceIte]
    rv_window code ex
    refine rest _ shape ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_window code ex
    simp only [script, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine rest _ shape ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

end BtcLean.Impl.ISA.RV64.SchnorrHash

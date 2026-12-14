import BtcLean.Impl.ISA.RV64.ExecuteVerifierBlank

/-!
  # Both clear loops in the RV64 verifier constructor

  Checked claims:
  * The success and error blocks differ in their end register.
  * Both issue the same eight stores, preserving the error pair.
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

/-- The group preserves the stack, thread, record pointers and errors. -/
def ZeroRegs (r q : Nat → Word) : Prop :=
  q 2 = r 2 ∧ q 27 = r 27 ∧ q 6 = r 6 ∧ q 7 = r 7 ∧ q 22 = r 22 ∧ q 23 = r 23

/-- The original saved words persist through successive clear groups. -/
theorem ZeroRegs.trans {z : Nat → Word} (first : ZeroRegs r q) (next : ZeroRegs q z) :
    ZeroRegs r z := by
  obtain ⟨a, b, c, d, e, f⟩ := first
  obtain ⟨i, j, k, l, x, y⟩ := next
  exact ⟨i.trans a, j.trans b, k.trans c, l.trans d, x.trans e, y.trans f⟩

set_option maxHeartbeats 1300000 in
-- The branch reads a different end register at each of the two sites.
/-- Each constructor exit clears eight doublewords and compares its
incremented address with the end pointer held in x6 or x7. -/
theorem zeroVerifierGroup
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 64 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 64) (aligned : sp.toNat % 8 = 0)
    (dst : r 5 = sp) (ok : Bool) :
    CheckedArrives p
      ⟨btcdRV64NewBaseSigVerifierBase + (if ok then 370 else 294), r, m⟩ (fun t =>
        t.pc = (if (if ok then r 7 else r 6) = sp + 64 then
          btcdRV64NewBaseSigVerifierBase + (if ok then 410 else 334) else
          btcdRV64NewBaseSigVerifierBase + (if ok then 370 else 294)) ∧
        t.mem = verifierBlank m sp 8 ∧ t.regs 5 = sp + 64 ∧ ZeroRegs r t.regs) := by
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    simp only [dst, store64]
    refine ⟨?_, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 8) write aligned (by decide) (by decide)
        (by decide)
    have mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
        (storeLE 8 m sp 0) := mapped.afterStore 8 0 (by
      have gap := safe.storeField 0 8 (by decide)
      rw [show sp + BitVec.ofNat 64 0 = sp from BitVec.add_zero sp] at gap
      exact gap)
    iterate 7
      rv_block mapped
      simp only [dst, store64]
      apply frameStore mapped safe write aligned (by decide) (by decide)
      intro mapped
    rv_block mapped
    simp only [dst, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨_, .refl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [bne_iff_ne, Ne, ite_not]
      split <;> rfl
    · simp [verifierBlank, word]

end BtcLean.Impl.ISA.RV64.Execute

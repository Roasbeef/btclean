import BtcLean.Impl.ISA.RV64.EvalPayloadExcessPath

/-!
  # The checked RV64 excess-depth report

  Checked claims:
  * A 1001st push reaches the error with the two empty alternate cursors.
  * The error branch records false and writes status seven if requested.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence (Current Reached Store Stable Registers retainedCaller)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


/-- The combined count is 1001. The branch retains the empty
alternate-stack bounds used by the subsequent cleanup. -/
theorem checkDepth (state : Spare.Ready base 1000 r m t)
    (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p t (fun u =>
      u.pc = base + 5608 ∧ Spare.Held r u.regs ∧ u.regs 24 = -1 ∧
      u.regs 25 = 0 ∧ u.regs 26 = 0 ∧ u.mem = m) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨atTest, held, active, main, inv, alt, last, same⟩ := state
  dsimp only at atTest held active main inv alt last same
  subst pc mem
  rv_window mapped ex
  simp only [main, inv, alt, last, BitVec.sub_self, BitVec.zero_sshiftRight, BitVec.zero_mul,
    BitVec.zero_add, word, BitVec.toNat_ofNat, BitVec.reduceToNat, decide_eq_true_eq]
  rw [ite_eq_right (by omega)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, ?_, active, alt, last, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The depth error selects false before cleanup and writes the
stack-size code only when a status pointer is present. -/
theorem reportDepth (mapped : Text.Mapped base coreRV64EvalScript m)
    (alt : r 26 = 0) (last : r 25 = 0) (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 5608, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 7) := by
  rv_window mapped ex
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
    rv_window mapped ex
    rv_window mapped ex
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base coreRV64EvalScript (storeLE 4 m (r 19) 7) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 7).trans
        (mapped i hi)
    have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
    have part := region_mapped now 0 1408
    have use := region_span ex.2 fits
    rw [BitVec.add_zero] at part use
    have code : Text.Mapped base body (storeLE 4 m (r 19) 7) := part
    have fetch : TextAccess p base body.size := ⟨ex.1, use⟩
    rv_block code 538
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

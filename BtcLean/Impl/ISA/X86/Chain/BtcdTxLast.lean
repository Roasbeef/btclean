import BtcLean.Impl.ISA.X86.Chain.BtcdTxCoinbase

/-!
  # The last clause of btcd's transaction check on x86-64

  CheckTransactionSanity bounds the script of a coinbase transaction. In all
  other transactions it looks for an input that spends the null output.

  Checked claims:
  * `leads_txLast`: the function finds an error exactly when the last clause of
    the rule fails.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given TxAt)
open BtcLean.Impl.ISA.RV64.Chain (null_parts coinbase_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r r₀ : Nat → Word} {m m₀ : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function goes on at `0x7c942b` or at `0x7c9555` when the clause fails and
otherwise at `0x7c94ef`. -/
theorem leads_txLast {post : State → Prop} {a : Word} {e cost : Nat} (lib : BlockLibrary G)
    (gl : Globals G S) (ready : Ready G S r₀ m₀ [(r₀ 4 + 8#64, 8)] [] (G.deep + 592) cost)
    (slot : Owned (reads G.p) (writes G.p) 8 (r₀ 4 + 8#64, 8))
    (outer : Shown (reads G.p) 8 (r₀ 0, 8)) (outer' : Within S.I (r₀ 0, 8))
    (msg : readLE S.start (r₀ 0) 8 = a) {tx : Tx} (at_ : TxAt G.base S a tx)
    (some : slots tx ≠ []) (st : TxState G S r₀ m₀ cost a e r m) (at0 : r 0 = a)
    (bad : ¬(if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) →
      ∀ q g heap at_, at_ = 0x7c942b#64 ∨ at_ = 0x7c9555#64 →
      TxState G S r₀ m₀ cost a e q heap → Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post)
    (good : (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) → ∀ q g heap,
      TxState G S r₀ m₀ cost a e q heap → Leads G.p G.lib ⟨0x7c94ef#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c938b#64, r, f, m, fs⟩ post := by
  have shown : Shown (reads G.p) 8 _ := at_.shown
  have within := at_.own
  have len := at_.ins.len
  have lt := at_.ins.small
  simp only [BitVec.add_assoc, addLiterals] at len
  refine leads_txCoinbase lib gl ready slot outer outer' msg at_ some st at0
    (fun yes q g heap at0 st => ?_) fun no q g heap at0 st => ?_
  · rw [ite_eq_left yes] at bad good
    obtain ⟨x, one, null⟩ := (coinbase_slots tx).mp yes
    have rows := at_.inputs
    have ins : tx.body.inputs.val = [x.input] := by rw [← slots_inputs, one]; rfl
    rw [one] at rows len
    rw [List.length_singleton] at len
    obtain ⟨shown₁, inside, input, -⟩ := rows
    have shown' : Shown (reads G.p) 8 _ := shown₁
    have shownx : Shown (reads G.p) 8 _ := input.shown
    have ownx := input.own
    have size := input.script.1.len
    have small := input.script.1.small
    simp only [BitVec.add_assoc, addLiterals] at size
    simp only [Tx.FirstScriptSigSizeWithinCoinbaseBounds, ins,
      Consensus.minCoinbaseScriptSigSize, Consensus.maxCoinbaseScriptSigSize] at bad good
    obtain ⟨now, code, mid, own, arg⟩ := st
    xgo_resume 584
    xgo_run
    have both : (BitVec.ofNat 64 x.input.scriptSig.code.val.length +
        18446744073709551614#64).toNat ≤ 98 ↔ 2 ≤ x.input.scriptSig.code.val.length ∧
        x.input.scriptSig.code.val.length ≤ 100 := by
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    refine leads_branch (fun fits => ?_) fun wrong => ?_
    · exact good (both.mp fits) _ _ _ (by xtx_state)
    · exact bad (both.not.mp wrong) _ _ _ _ (.inl rfl) (by xtx_state)
  · rw [ite_eq_right no] at bad good
    obtain ⟨now, code, mid, own, arg⟩ := st
    have eq : (∀ x ∈ slots tx, x.input.prevout ≠ OutPoint.null) ↔ tx.AllInputOutpointsNeNull := by
      simp [Tx.AllInputOutpointsNeNull, TxBody.spends, ← slots_inputs]
    rw [← eq] at bad good
    xgo_resume 584
    xgo_run 1864
    exact leads_txNulls lib gl ready lt (slots tx) (by xtx_state) (i := 0) (by omega) (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (rows_first at_.inputs) (by xtx_fact) (by xtx_fact)
      (fun h q g heap => bad h q g heap _ (.inr rfl)) good

end BtcLean.Impl.ISA.X86.Chain

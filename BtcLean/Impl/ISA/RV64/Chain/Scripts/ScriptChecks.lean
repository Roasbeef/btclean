import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRound

/-!
# The loop that checks the scripts

The function checks one input per round. It leaves the loop after the last input, or at the first
input whose check fails.

Checked claims:

* `leads_scriptChecks`: the loop checks all inputs, or finds one that fails.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m start entry mm : Memory}
  {cost : Tx → List Coin → Nat → Nat} {outs : List (List UInt8 × Word)}

/-- The loop checks all inputs, or finds one that fails. -/
theorem leads_scriptChecks (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (run : ScriptRun p H K r tx coins b outs m entry)
    (check : RunsCheck lib K flags cost start) (early : Frozen p start entry)
    (heaps : lib.Covers (heapLibrary H))
    (loop : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry 0 u mm)
    (some : 0 < coins.length)
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (room : ∃ k, H.room entry (k + scriptCost (cost tx coins) coins.length))
    (u9 : u 9 = 0#64) (u14 : u 14 = 0#64) (u24 : u 24 = b) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 534#64, u, mm⟩ fun out =>
      (∃ i < coins.length,
        ScriptFailed p lib H K cell r flags tx coins (cost tx coins) entry i u out) ∨
        out.pc = coreRV64CheckInputScriptsBase + 1438#64 ∧
          ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry coins.length
            out.regs out.mem := by
  -- Two states of the loop agree on its registers.
  have agree {i j : Nat} {v w : Nat → Word} {one two : Memory}
      (h : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry i v one)
      (k : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry j w two) :
      Keeps [3, 4, 18, 19, 20, 22, 23, 25, 26] v w := by
    intro n mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h.kept 3 (by decide)).trans (k.kept 3 (by decide)).symm
    · exact (h.kept 4 (by decide)).trans (k.kept 4 (by decide)).symm
    · exact h.u18.trans k.u18.symm
    · exact h.u19.trans k.u19.symm
    · exact h.u20.trans k.u20.symm
    · exact h.u22.trans k.u22.symm
    · exact h.u23.trans k.u23.symm
    · exact h.u25.trans k.u25.symm
    · exact h.u26.trans k.u26.symm
  have rounds (left : Nat) : ∀ i v mid, left + i = coins.length → 0 < left →
      ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry i v mid →
      v 9 = BitVec.ofNat 64 i → v 14 = BitVec.ofNat 64 i → v 24 = b →
      Leads p lib ⟨coreRV64CheckInputScriptsBase + 534#64, v, mid⟩ fun out =>
        (∃ i < coins.length,
          ScriptFailed p lib H K cell r flags tx coins (cost tx coins) entry i u out) ∨
          out.pc = coreRV64CheckInputScriptsBase + 1438#64 ∧
            ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry coins.length
              out.regs out.mem := by
    induction left with
    | zero => intro i v mid _ positive; omega
    | succ left ih =>
      intro i v mid sum _ now v9 v14 v24
      refine (leads_scriptRound site run check early heaps now (by omega) few room v9 v14 v24).bind
        fun out back => ?_
      rcases back with failed | ⟨next, v9', last⟩
      · exact .done (.inl ⟨i, by omega,
          { failed with regs := fun n mem => (failed.regs n mem).trans (agree now loop n mem) }⟩)
      · by_cases done : i + 1 = coins.length
        · rw [ite_eq_left done] at last
          exact .done (.inr ⟨last, done ▸ next⟩)
        · rw [ite_eq_right done] at last
          obtain ⟨pc, v14', v24'⟩ := last
          obtain ⟨at_, w, heap⟩ := out
          dsimp only at pc v14' v24' v9' next
          subst pc
          exact ih (i + 1) w heap (by omega) (by omega) next v9' v14' v24'
  exact rounds coins.length 0 u mm rfl some loop u9 u14 u24

end BtcLean.Impl.ISA.RV64.Chain

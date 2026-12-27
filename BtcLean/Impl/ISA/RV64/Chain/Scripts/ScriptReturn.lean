import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptSaved

/-!
# The return of CheckInputScripts

All paths go to one place with the result in a saved register. The function checks the guard,
restores the registers and returns.

Checked claims:

* `leads_scriptReturn`: the function returns the result.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell result : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F rs : List (Word × Nat)} {m mm : Memory}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The function returns with the result of register 8. -/
theorem leads_scriptReturn (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (stored : ScriptSaved p lib cell r flags mm) (top : u 2 = r 2 - 752#64)
    (value : u 8 = result) (kept : Keeps [3, 4] u r) (keeps : H.Keeps rs m mm)
    (ok : ∀ q : Nat → Word, q 10 = result → out q mm) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1444#64, u, mm⟩
      (Handed H ⟨coreRV64CheckInputScriptsBase, r, m⟩ rs out) := by
  have stack := site.stack
  have code := stored.code .checkInputScripts
  have slot := stored.host.slot
  have slotValue := stored.host.slotValue
  have guard := stored.host.guard
  have sg := stored.sg
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, -, -, -, -, -, -, -⟩ :=
    stored
  rv_run code
  rv_run code
  exact handed_back site.link rfl (by rv_fact) (by rv_keeps) keeps (ok _ (by rv_fact))

end BtcLean.Impl.ISA.RV64.Chain

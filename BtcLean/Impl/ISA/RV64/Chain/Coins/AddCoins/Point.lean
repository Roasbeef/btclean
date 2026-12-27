import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Place

/-!
# The hash of the outpoint that `AddCoins` builds

Checked claims:

* `putPoint`: the function copies the hash of the transaction into its frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {coins : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m m₀ mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The function has copied the hash of the transaction. -/
theorem putPoint (site : PutSite V r tx coins height F m) (step : Frozen p m heap)
    (regs : PutRegs tx i r u) (saved : PutSaved p lib cell r heap) (words : PutWords r height heap)
    (taken : H.Owned heap (r 2 - 16688#64) 16688) :
    Leads p lib ⟨coreRV64AddCoinsBase + 102#64, u, heap⟩
      (Reached (coreRV64AddCoinsBase + 186#64) fun q out => PutRegs tx i r q ∧
        q 22 = baseFlag tx ∧ q 19 = BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) ∧
        PutSaved p lib cell r out ∧ PutWords r height out ∧
        Since H [] [(r 2 - 16688#64, 16688)] 0 heap out ∧ Frozen p heap out ∧
        Spells (r 2 - 208#64) tx.txid.bytes out) := by
  have stack := site.stack
  have object := site.object.frozen step
  have source := object.object
  have bytes := object.txid
  have size : tx.txid.bytes.length = 32 := tx.txid.length_val
  clear object
  obtain ⟨hash, double⟩ := id words
  obtain ⟨u2, u8, u9, u18, u20, u21, u23, u24, u25, u26, kept⟩ := id regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, lib₁, _⟩ := id saved.host
  have code' := saved.code .addCoins
  obtain ⟨shown, fixed⟩ := source
  rv_run code' 170
  rv_run code'
  rv_call (leads_copy (n := 32) (al := 1) (be := 1) lib₁) with q out changes ⟨-, copied⟩
  rw [show r 2 + 18446744073709551408#64 = r 2 - 208#64 by bv_decide,
    show r 2 - 304#64 - 4096#64 = r 2 - 4400#64 by rw [BitVec.sub_sub]; rfl] at changes
  rw [show r 2 + 18446744073709551408#64 = r 2 - 208#64 by bv_decide] at copied
  have stores : Changes [(r 2 - 208#64, 32), (r 2 - 4400#64, 4096)] heap out := changes
  have copied : Copy heap out (r 2 - 208#64) (r 11 + 57#64) 32 := copied
  have still : Frozen p heap out := changes_frozen (p := p) stores (by
    simpa using ⟨by region, by region⟩)
  have part : ∀ q ∈ [(r 2 - 208#64, 32), (r 2 - 4400#64, 4096)],
      Part q (r 2 - 16688#64, 16688) := by simpa using ⟨by region, by region⟩
  have since : Since H [] [(r 2 - 16688#64, 16688)] 0 heap out :=
    (Since.changes stores fun q mem => taken_part taken (part q mem)).parts fun q mem =>
      ⟨_, .head _, part q mem⟩
  refine reached ⟨?_, by rv_fact, by rv_fact, saved.copied still (changes_copy stores (by
    simpa using ⟨by region, by region⟩)), words.copied (changes_copy stores (by
      simpa using ⟨by region, by region⟩)), since, still, ?_⟩
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · exact bytes.copied (size ▸ copied)

end BtcLean.Impl.ISA.RV64.Chain

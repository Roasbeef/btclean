import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyParts
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyTools
import BtcLean.Impl.ISA.RV64.Chain.Connect.SearchRegs
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# One request in the search for old outputs

Checked claims:

* `searchPoint`: the function copies the hash of the transaction.
* `searchOutput`: it asks the set for one output.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainState)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell n c a last : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {x : Option Hash256} {y : Hash256} {tx : Tx} {spent j : Nat}
  {m heap : Memory}

private theorem vout_word : (madePoint tx j).vout.toBitVec.setWidth 64 =
    ((BitVec.ofNat 64 j >>> 0).setWidth 32).setWidth 64 := by
  have low : (madePoint tx j).vout.toBitVec = (BitVec.ofNat 64 j).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [madePoint]
  rw [low]
  rfl

set_option maxRecDepth 65536 in
/-- The function copies the hash of the transaction. -/
theorem searchPoint (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (regs : SearchRegs r last u) (held : EarlyHeld r c y u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) (object : TxAt p a tx heap)
    (u11 : u 11 = a) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 996#64, u, heap⟩
      (Reached (coreRV64ConnectBlockBase + 1020#64) fun q out => (SearchRegs r last q ∧
        q 8 = u 8 ∧ q 20 = coreRV64HaveCoinBase ∧ q 25 = u 25) ∧ EarlyHeld r c y q out ∧
          EarlyOpen site lib cell x spent F' [] out ∧
            Spells (r 2 - 1208#64) tx.txid.bytes out) := by
  have stack := site.stack
  obtain ⟨table, tableShown, tableAt, entryShown, entry⟩ := V.virtual now.state.over.view
  obtain ⟨given, givenFixed⟩ := object.object
  obtain ⟨⟨u2, u9, -, -, -⟩, u18, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64ConnectBlockBase + 1020#64 := by subst regs'; rfl
  have w8 : w 8 = u 8 := by subst regs'; rfl
  have w10 : w 10 = r 2 - 1208#64 := by subst regs'; rv_fact
  have w11 : w 11 = a + 57#64 := by subst regs'; rv_fact
  have w12 : w 12 = BitVec.ofNat 64 32 := by subst regs'; rfl
  have w20 : w 20 = coreRV64HaveCoinBase := by subst regs'; rv_fact
  have w25 : w 25 = u 25 := by subst regs'; rfl
  replace held : EarlyHeld r c y w heap := by subst regs'; exact held.turn rfl rfl
  replace regs : SearchRegs r last w := regs.after (by
    subst regs'
    clear u2 u9 u18 u11
    rv_keeps)
  clear regs' u2 u9 u18 tableAt entry tableShown entryShown
  have low : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.early.u2, BitVec.sub_sub]; rfl
  have size : tx.txid.bytes.length = 32 := tx.txid.length_val
  have call := leads_copy (r := w) (m := heap) (n := 32) (al := 1) (be := 1)
    now.state.saved.host.bytes (by rw [w1]; decide) (by rw [low]; region) w12 (by decide)
    (by rw [w11]; region) (by rw [w10]; region) (by rw [low, w11]; region)
    (by rw [low, w10]; region) (by rw [w10, w11]; region)
  refine leads_after call now.state.saved.host.keep ?_
  rw [w1, w10, w11, low]
  rintro q out top kept stores ⟨-, copy⟩ still
  obtain ⟨-, held, now⟩ := now.returned regs.early held top kept stores still (by
    rv_each ⟨.inr (by region), .inl (by region)⟩)
  exact reached ⟨⟨regs.after (by rv_keeps), (kept 8 (by decide)).trans w8,
    (kept 20 (by decide)).trans w20, (kept 25 (by decide)).trans w25⟩, held, now,
    object.txid.copied (size ▸ copy)⟩

set_option maxRecDepth 65536 in
/-- The function asks the set for the output `j` of the transaction. -/
theorem searchOutput {total : Nat} (site : ConnectSite B K r pow s b e rest n c t F m)
    (tools : EarlyTools B lib m) (all : ∃ k, V.room (r 14) m (k + total))
    (few : spent + V.cost ≤ total) (regs : SearchRegs r last u) (held : EarlyHeld r c y u heap)
    (now : EarlyOpen site lib cell x spent F' [] heap) (object : TxAt p a tx heap)
    (u11 : u 11 = a) (u8 : u 8 = BitVec.ofNat 64 j) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 996#64, u, heap⟩ fun out =>
      ((SearchRegs r last out.regs ∧ out.regs 8 = BitVec.ofNat 64 j ∧ out.regs 25 = u 25) ∧
        EarlyHeld r c y out.regs out.mem ∧
          ∃ F'', EarlyOpen site lib cell none (spent + V.cost) F'' [] out.mem) ∧
      (out.pc = coreRV64ConnectBlockBase + 974#64 ∧ madePoint tx j ∉ s.utxos ∨
        out.pc = coreRV64ConnectBlockBase + 1032#64 ∧ madePoint tx j ∈ s.utxos) := by
  refine (searchPoint site tools regs held now object u11).bind ?_
  clear regs held now object
  rintro ⟨pc, w, mid⟩ ⟨rfl, ⟨regs, w8, w20, w25⟩, held, now, hash⟩
  replace w8 := w8.trans u8
  dsimp only at regs w8 w20 w25 held now hash ⊢
  have stack := site.stack
  obtain ⟨⟨u2, u9, -, -, -⟩, u18, -, -⟩ := id regs
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code' 164
  refine leads_pause (known := fun out => Changes [(r 2 - 1176#64, 4)] mid out ∧
    readLE out (r 2 - 1176#64) 4 = (madePoint tx j).vout.toBitVec.setWidth 64)
    ⟨by region, by rw [vout_word]; rv_fact⟩ ?_
  rintro heap ⟨stores, vout⟩
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have copy : Copy mid heap (r 2 - 1208#64) (r 2 - 1208#64) 32 :=
    changes_copy stores (by simpa using by region)
  replace hash : Spells (r 2 - 1208#64) tx.txid.bytes heap :=
    hash.copied (tx.txid.length_val.symm ▸ copy)
  obtain ⟨-, held, now⟩ := now.returned regs.early held (q := w) rfl (fun _ _ => rfl) stores still
    (by simpa using .inr (by region))
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  clear copy still stores
  rv_run code'
  refine name_regs fun v regs' => ?_
  have v1 : v 1 = coreRV64ConnectBlockBase + 1030#64 := by subst regs'; rfl
  have v8 : v 8 = BitVec.ofNat 64 j := by subst regs'; rv_fact
  have v10 : v 10 = r 14 := by subst regs'; rv_fact
  have v11 : v 11 = r 2 - 1208#64 := by subst regs'; rv_fact
  have v25 : v 25 = u 25 := by subst regs'; rv_fact
  replace held : EarlyHeld r c y v heap := by subst regs'; exact held.turn rfl rfl
  replace regs : SearchRegs r last v := regs.after (by
    subst regs'
    clear u2 u9 u18 w20 w8 w25
    rv_keeps)
  clear regs' u2 u9 u18 w20 w8 w25 code'
  have low : v 2 - 65536#64 = r 2 - 68656#64 := by rw [regs.early.u2, BitVec.sub_sub]; rfl
  have mine := now.state.over.mine _ (.head _)
  have away := now.state.over.away _ (.head _)
  have under : Part (r 2 - 68656#64, 65536) (connectStack r) := by region
  have place : Part (r 2 - 1208#64, 36) (connectStack r) := by region
  have coin : CoinSite V 65536 v s.utxos F' (madePoint tx j) heap := by
    refine ⟨by rw [v1]; decide, by rw [low]; region, low ▸ taken_part mine under, ?_,
      v10 ▸ now.state.over.view, ⟨by rw [v11]; region, v11 ▸ hash, by rw [v11]; rv_fact⟩,
      .inr ⟨v11 ▸ taken_part mine place, ?_⟩, v10 ▸ now.state.over.room all few⟩
    · rw [low]
      exact fun f inside => (away f (List.mem_append_left _ inside)).mono_right under
    · rw [low, v11]
      intro q hit
      rcases List.mem_append.mp hit with hit | hit
      · exact (away q (List.mem_append_left _ hit)).mono_right place
      · rw [List.mem_singleton.mp hit]
        region
  have call := leads_haveCoin now.state.saved.host now.state.saved.coins
    (FetchesCoins.frozen tools.fetch now.state.over.same) .refl coin
  clear coin mine away under place hash vout
  unfold HaveCoinBack at call
  refine leads_handed call now.state.saved.host.keep ?_
  rw [v1, v10, low]
  rintro q out top kept - ⟨step, F'', grown, view, answer⟩ still
  obtain ⟨-, held, now⟩ := now.asked regs.early held top kept step still grown view (by
    simpa using .inl (by region))
  replace regs : SearchRegs r last q := regs.after (by rv_keeps)
  have q8 := (kept 8 (by decide)).trans v8
  have q25 := (kept 25 (by decide)).trans v25
  clear call v1 v8 v10 v11 v25 low top kept step still grown view
  have code' := connectRepeats_loaded (now.state.saved.code .connectBlock)
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨⟨⟨regs, q8, q25⟩, held, F'', now⟩, .inl ⟨rfl, fun old => ?_⟩⟩
    rw [ite_eq_left (Finmap.lookup_isSome.2 old)] at yes
    exact absurd yes (by decide)
  · refine .done ⟨⟨⟨regs, q8, q25⟩, held, F'', now⟩, .inr ⟨rfl, not_not.mp fun new => no ?_⟩⟩
    rw [ite_eq_right fun some => new (Finmap.lookup_isSome.1 some)]

end BtcLean.Impl.ISA.RV64.Chain

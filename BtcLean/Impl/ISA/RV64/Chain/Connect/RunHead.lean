import BtcLean.Impl.ISA.RV64.Chain.Connect.RunScan
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite

/-!
# The start of a round in the loop of `ConnectBlock`

Checked claims:

* `runHead`: the function reads the address of the transaction and tests whether it is a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost : Nat} {txs : List Tx}
  {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- The records of a vector take 104 bytes when there is one record. -/
private theorem record_end {n : Nat} (b : Word) (small : 104 * n < 2 ^ 64) :
    b + BitVec.ofNat 64 (104 * n) - b = 104#64 ↔ n = 1 := by
  rw [add_sub_cancel_word]
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [toNat_small small, toNat_small (by omega)] at this
    omega
  · rintro rfl
    rfl

set_option maxRecDepth 65536 in
/-- The function has the transaction `i`. A coinbase has no checks of its inputs. -/
theorem runHead (site : RunSite p lib r C txs e rest b m) (lt : i < txs.length)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (u14 : u 14 = b) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 1810#64, u, heap⟩ fun t => ∃ a',
      TxAt p a' txs[i] t.mem ∧
        RunState V lib cell r C K F m a' i cost fees coins spent F' o len t.regs t.mem ∧
          (t.pc = coreRV64ConnectBlockBase + 1856#64 ∧ ¬txs[i].Coinbase ∨
            t.pc = coreRV64ConnectBlockBase + 2296#64 ∧ txs[i].Coinbase) := by
  have stack := site.stack
  obtain ⟨⟨shown, fixed⟩, a', ptr, object⟩ := site.object now.memory.over.same lt
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ := id object.inputs
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ :=
    (site.inverses.frozen now.memory.over.same).words
  have count := (site.fits _ (List.getElem_mem lt)).many
  unfold largeLimit at count
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  rv_run code' 6
  rw [show BitVec.ofNat 64 i <<< 4 = BitVec.ofNat 64 (16 * i) from by
    rw [BitVec.ofNat_mul]
    generalize BitVec.ofNat 64 i = x
    bv_decide, BitVec.add_comm]
  rv_run code' 46
  rw [ite_congr (propext (record_end (n := txs[i].body.inputs.val.length) start (by omega)))
    (fun _ => rfl) fun _ => rfl]
  refine leads_pause (known := fun mid => Changes [(r 2 - 3064#64, 8)] heap mid ∧
    TxAt p a' txs[i] mid ∧ Rows p (InputAt p) 104 start txs[i].body.inputs.val mid)
      ⟨by region, object, rows⟩ ?_
  clear object rows code' shown fixed ptr listShown listFixed first last perInput perInputFixed
    inverse
  rintro mid ⟨stores, object, rows⟩
  have coinbase := coinbase_point_iff rows
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have part : Part (r 2 - 3064#64, 8) (r 2 - 3064#64, 8) := .refl
  have next (w : Nat → Word) (regs : RunRegs r a' i w) :
      RunState V lib cell r C K F m a' i cost fees coins spent F' o len w mid :=
    (now.stores stores still (by simp [connectScratch, part]) (w := u) fun _ _ => rfl).turn
      regs
  have code := now.saved.code.frozen still
  have regs' {w : Nat → Word} (w8 : w 8 = a') (same : Keeps [2, 3, 4, 9, 21, 24, 26] w u) :
      RunRegs r a' i w := by
    constructor
    case kept => exact fun k mem => (same k (by revert k; decide)).trans (kept k mem)
    case u8 => exact w8
    all_goals rwa [same _ (by decide)]
  by_cases one : txs[i].body.inputs.val.length = 1
  · rw [ite_eq_left one]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    have scans := connectScans_loaded (code .connectBlock)
    rv_run scans 44
    refine (leads_nullScan (b := start) (cur := 15) (fun j lt w same at_ => runScan code shown' j lt
      w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, w, out⟩ ⟨rfl, same, ⟨at_, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have w8 : w 8 = a' := (same 8 (by decide)).trans (by rv_fact)
    all_goals have w12 : w 12 = start := (same 12 (by decide)).trans (by rv_fact)
    all_goals have same : Keeps [2, 3, 4, 9, 21, 24, 26] w u := by rv_keeps
    · exact .done ⟨a', object, next _ (regs' w8 same), .inl ⟨rfl, fun yes =>
        other ((coinbase.mp yes).2.1 j lt)⟩⟩
    · obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run scans
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rv_run scans
        exact .done ⟨a', object, next _ (regs' (by rv_fact) (by dsimp only; rv_keeps)), .inr ⟨rfl,
          coinbase.mpr ⟨one, zeros, number.trans (mark.mp yes)⟩⟩⟩
      · exact .done ⟨a', object, next _ (regs' (by rv_fact) (by dsimp only; rv_keeps)), .inl ⟨rfl,
          fun yes => no (mark.mpr (number.symm.trans (coinbase.mp yes).2.2))⟩⟩
  · rw [ite_eq_right one]
    exact .done ⟨a', object, next _ (regs' (by rv_fact) (by dsimp only; rv_keeps)), .inl ⟨rfl,
      fun yes => one (coinbase.mp yes).1⟩⟩

end BtcLean.Impl.ISA.RV64.Chain

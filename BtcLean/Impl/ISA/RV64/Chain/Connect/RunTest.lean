import BtcLean.Impl.ISA.RV64.Chain.Connect.RunScan
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite

/-!
# The second coinbase test in the loop of `ConnectBlock`

Checked claims:

* `runTest`: the function checks the scripts of a transaction exactly when it is not a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost : Nat} {tx : Tx}
  {m heap : Memory}

/-- The offset of the last record is zero when the vector has 104 bytes. -/
private theorem size_one {b x : Word} (eq : b + (x + 18446744073709551512#64) = b) :
    x = 104#64 := by
  bv_decide

/-- The last record of a vector is the first one when there is one record. -/
private theorem last_first {n : Nat} (b : Word) (small : 104 * n < 2 ^ 64) :
    b + (BitVec.ofNat 64 (104 * n) + 18446744073709551512#64) = b ↔ n = 1 := by
  constructor
  · intro eq
    have := congrArg BitVec.toNat (size_one eq)
    rw [toNat_small small, toNat_small (by omega)] at this
    omega
  · rintro rfl
    exact BitVec.add_zero b

set_option maxRecDepth 65536 in
/-- The test. It changes registers only. -/
theorem runTest (fit : TxFit tx) (object : TxAt p a tx heap)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2328#64, u, heap⟩ fun t => t.mem = heap ∧
      RunState V lib cell r C K F m a i cost fees coins spent F' o len t.regs heap ∧
        (t.pc = coreRV64ConnectBlockBase + 2340#64 ∧ ¬tx.Coinbase ∨
          t.pc = coreRV64ConnectBlockBase + 2476#64 ∧ tx.Coinbase) := by
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ := id object.inputs
  have count := fit.many
  unfold largeLimit at count
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  have coinbase := coinbase_point_iff rows
  rv_run code' 546
  rw [ite_congr (propext (last_first (n := tx.body.inputs.val.length) start (by omega)))
    (fun _ => rfl) fun _ => rfl]
  have done {w : Nat → Word} {x : Word} (same : Keeps [2, 3, 4, 8, 9, 21, 24, 26] w u)
      (which : x = coreRV64ConnectBlockBase + 2340#64 ∧ ¬tx.Coinbase ∨
        x = coreRV64ConnectBlockBase + 2476#64 ∧ tx.Coinbase) :
      Leads p lib ⟨x, w, heap⟩ fun t => t.mem = heap ∧
        RunState V lib cell r C K F m a i cost fees coins spent F' o len t.regs heap ∧
          (t.pc = coreRV64ConnectBlockBase + 2340#64 ∧ ¬tx.Coinbase ∨
            t.pc = coreRV64ConnectBlockBase + 2476#64 ∧ tx.Coinbase) :=
    .done ⟨rfl, now.turn (now.regs.after same), which⟩
  by_cases one : tx.body.inputs.val.length = 1
  · rw [ite_eq_left one]
    obtain ⟨shown', fixed'⟩ : Given p 8 (start, 104) := by
      have := rows.at (i := 0) (by omega)
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this.record
    have scans := connectScans_loaded (now.saved.code .connectBlock)
    clear code' u2 u8 u9 u21 u24 u26 kept
    rv_run scans 104
    refine (leads_nullScan (b := start) (cur := 15) (fun j lt w same at_ => runScanAgain
      now.saved.code shown' j lt w (by rw [same 13 (by decide)]; rv_fact) at_) (by rv_fact)).bind ?_
    rintro ⟨pc, w, out⟩ ⟨rfl, same, ⟨at_, j, lt, other⟩ | ⟨at_, zeros⟩⟩
    all_goals dsimp only at at_ same
    all_goals subst at_
    all_goals have w12 : w 12 = start := (same 12 (by decide)).trans (by rv_fact)
    all_goals have same : Keeps [2, 3, 4, 8, 9, 21, 24, 26] w u := by rv_keeps
    · exact done same (.inl ⟨rfl, fun yes => other ((coinbase.mp yes).2.1 j lt)⟩)
    · obtain ⟨vout, number⟩ : ∃ v, readLE out (start + 32#64) 4 = v := ⟨_, rfl⟩
      have clip := clip_four out (start + 32#64)
      rw [number] at clip
      have mark := number_mark clip
      rv_run scans
      refine leads_branch (fun yes => ?_) fun no => ?_
      · rv_run scans
        exact done (by rv_keeps) (.inr ⟨rfl, coinbase.mpr ⟨one, zeros,
          number.trans (mark.mp yes)⟩⟩)
      · exact done (by rv_keeps) (.inl ⟨rfl, fun yes => no (mark.mpr (number.symm.trans
          (coinbase.mp yes).2.2))⟩)
  · rw [ite_eq_right one]
    clear u2 u8 u9 u21 u24 u26 kept
    exact done (by rv_keeps) (.inl ⟨rfl, fun yes => one (coinbase.mp yes).1⟩)

end BtcLean.Impl.ISA.RV64.Chain

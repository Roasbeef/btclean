import BtcLean.Impl.ISA.X86.Chain.BtcdInputYoung
import BtcLean.Impl.ISA.X86.Chain.CostState

/-!
  # The error of a missing coin in btcd's GetSigOpCost on x86-64

  Checked claims:
  * `costError_missing`: the function returns a RuleError if the view has no coin for an input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given Pool same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {q : Nat → Word} {heap : Memory} {g g₀ : Flags} {fs : Word} {D : Nat}

set_option maxRecDepth 65536 in
/-- The view has no coin for an input, or it is spent. -/
theorem costError_missing (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 248 ≤ depth) (cheap : idCost G tx + 4 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 248 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (state : CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 32 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (mid : Midway G 240 u start q heap)
    (shown : Shown (reads G.p) 8 (readLE heap (u 4 + 18446744073709551512#64) 8, 36))
    (own : Within S.I (readLE heap (u 4 + 18446744073709551512#64) 8, 36))
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last → claim q last) :
    Leads G.p G.lib ⟨0x7c6d5e#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectSigCostBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨tx_, view, map⟩ := kept
  delta costWrites costHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa42ba0#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have type_ : Within S.I (0xa42e20#64, 48) := gl.outPoint.own
  have size_ : readLE S.start 0xa42e20#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  xgo_resume 240
  have flag := rt.flag
  generalize o_ : readLE heap (u 4 + 18446744073709551512#64) 8 = o at *
  xgo_run
  have none : Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551368#64)
    ((o, 36) :: [(u 4 + 18446744073709551368#64, 248), (u 4 + 8#64, 32), (u 4, 8), (u 1, 8)]) []
      heap := ⟨nofun, nofun, nofun, nofun⟩
  refine leads_coinId (i := i) (tx := tx) lib.maps now pool none (fun _ _ _ => nofun) coins rt
    lib.msg gl.types gl.types' merkle sizes ?_ two small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ deep
    ?_ ?_ ?_ ?_ (by omega) ?_ ?next
  case next =>
    clear pool coins none
    xgo_next y mid ⟨-, -, ⟨hs', coins, pool, -, more, mem⟩, shown', value⟩
    have was := pool
    have able := now.able
    clear value
    xgo_run
    xgo_keep pool rt.convTnoptr _ _ _ _ _ 36 4 with q₁ heap ⟨made, object, copy⟩
    replace pool := pool.cons_stores was able (by region) made
    have first := bytes
    clear was able bytes
    have was := pool
    have able := now.able
    xgo_run
    xgo_keep pool rt.convT64 _ _ _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
    replace pool := pool.cons_unseen was able (by region) unseen₂
    replace first := same_all first bytes
    clear was able bytes
    have was := pool
    have able := now.able
    xgo_run
    refine leads_printIn (j := 3) (qs := [(q₁ 0, 36), (q₂ 0, 8)]) lib.errors now pool mem
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?few ?shown ?_ ?_ ?args ?rest
    case few => decide
    case shown =>
      simp only [↓readPut]
      change Shown (reads G.p) 8 (_, 48)
      region
    case args =>
      intro i lt
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp only [↓readPut, Nat.mul_zero, Nat.zero_add, BitVec.add_zero,
        Nat.mul_one, Nat.reduceAdd, Nat.reduceMul, List.cons_append, List.nil_append]
      all_goals simp only [readMemory]
      · exact .outPoint (by region) (by region)
      · exact .plain (.hashPointer shown' (by region))
      · exact .plain (.number _ 8 (by decide) (by region) (by region))
    case rest =>
      xgo_next q₃ heap ⟨pool, bytes, short, made', text⟩
      replace pool := pool.cons_stores was able (by region) made'
      replace first := same_all first bytes
      clear was able bytes
      xgo_run
      xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v last ⟨fresh', error, copy'⟩
      xgo_run
      xgo_return
      exact finish _ _ ⟨by simp only [↓readPut], hs', coins.same lib.maps (same_all first bytes),
        fun s one => (more s one).last (pool.held s one)⟩
    all_goals xgo_side
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain

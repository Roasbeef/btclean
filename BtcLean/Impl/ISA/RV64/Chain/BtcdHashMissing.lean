import BtcLean.Impl.ISA.RV64.Chain.BtcdInputYoung
import BtcLean.Impl.ISA.RV64.Chain.CostState

/-!
  # The error of a missing coin in btcd's CountP2SHSigOps on RV64

  Checked claims:
  * `hashError_missing`: the function returns a RuleError if the view has no coin for an input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}
  {q : Nat → Word} {heap : Memory}

set_option maxRecDepth 65536 in
/-- The view has no coin for an input, or it is spent. -/
theorem hashError_missing (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 240 ≤ depth) (cheap : idCost G tx + 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551376#64, 240))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (away : Separate (costWrites (u 2) 24) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread)
    (state : CostState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) 24 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (top : q 2 = u 2 + 18446744073709551376#64)
    (thread : q 27 = G.thread)
    (shown : Shown G.p.readable 8 (readLE heap (u 2 + 18446744073709551504#64) 8, 36))
    (own : Within S.I (readLE heap (u 2 + 18446744073709551504#64) 8, 36))
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last → claim q last) :
    Leads G.p G.lib ⟨0x2fa0be#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectP2SHBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, tx_, view, map⟩ := kept
  delta costWrites costHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x52c600#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have type_ : Within S.I (0x52c880#64, 48) := gl.outPoint.own
  have size_ : readLE S.start 0x52c880#64 8 = 36#64 := gl.outPoint.read 0 8 36 (by decide)
  replace now := now.input own
  replace pool := pool.input own
  have still := now.world.still
  have skirts := now.skirts
  have flag := rt.flag
  generalize o_ : readLE heap (u 2 + 18446744073709551504#64) 8 = o at *
  go_run
  have none : Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551376#64)
    ((o, 36) :: [(u 2 + 18446744073709551376#64, 240), (u 2 + 8#64, 24), (u 12, 8)]) [] heap :=
      ⟨nofun, nofun, nofun, nofun⟩
  refine leads_coinId (i := i) (tx := tx) lib.maps now pool none (fun _ _ _ => nofun) coins rt
    lib.msg gl.types gl.types' jumps merkle sizes ?_ two small ?_ ?_ ?_ ?_ deep ?_ ?_ ?_ (by omega)
    ?_ ?next
  case next =>
    clear pool coins none
    go_next y mid ⟨-, -, ⟨hs', coins, pool, -, more, mem⟩, shown', value⟩
    have was := pool
    have able := now.able
    clear value
    go_run
    go_keep pool rt.convTnoptr _ _ _ 36 4 with q₁ heap ⟨made, object, copy⟩
    replace pool := pool.cons_stores was able (by region) made
    have first := bytes
    clear was able bytes
    have was := pool
    have able := now.able
    go_run
    go_keep pool rt.convT64 _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
    replace pool := pool.cons_unseen was able (by region) unseen₂
    replace first := same_all first bytes
    clear was able bytes
    have was := pool
    have able := now.able
    go_run
    refine leads_printIn (j := 3) (qs := [(q₁ 10, 36), (q₂ 10, 8)]) lib.errors now pool mem
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?few ?shown ?_ ?_ ?args ?rest
    case few => decide
    case shown =>
      simp only [↓readPut]
      change Shown G.p.readable 8 (_, 48)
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
      go_next q₃ heap ⟨pool, bytes, short, made', text⟩
      replace pool := pool.cons_stores was able (by region) made'
      replace first := same_all first bytes
      clear was able bytes
      go_run
      go_keep pool rt.convT _ _ _ 24 8 with v last ⟨fresh', error, copy'⟩
      go_run
      go_return
      exact finish _ _ ⟨by simp only [↓readPut], hs', coins.same lib.maps (same_all first bytes),
        fun s one => (more s one).last (pool.held s one)⟩
    all_goals go_side
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain

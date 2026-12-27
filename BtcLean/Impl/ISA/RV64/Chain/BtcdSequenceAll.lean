import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceBody
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates

/-!
  # btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_calcLock`: `calcSequenceLock` returns the pair of `calculateSequenceLocks` for the
    heights of the coins in the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {r : Nat → Word}
  {m : Memory} {hs ds : List (Word × Nat)} {n i depth : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {h : BlockHeader} {l : List BlockHeader}
  {active : Word → List BlockHeader → Prop} {seen : List BlockHeader → Prop}
  [Decidable (active 2#64 l)]

/-- The function takes at most this much from the heap. -/
def lockCost (G : Program) (D : DeploymentView) (tx : Tx) : Nat :=
  G.fee + D.cost + tx.body.inputs.val.length * (3 * G.fee + 176)

/-- The result of `calcSequenceLock`. -/
def LockResult (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView) (m : Memory)
    (p : Word) (bs : List Word) (txs : List Tx) (hs ds : List (Word × Nat)) (t : CoinTable)
    (n : Nat) (pair : Int × Int) (q : Nat → Word) (last : Memory) : Prop :=
  q 11 = 0#64 ∧ SequenceLockAt last (q 10) pair ∧ Owned G.p.readable G.p.writable 8 (q 10, 16) ∧
    Fresh G m last [] (q 10, 16) ∧ BlockCoins G S V last p bs txs hs t n ∧
    (∀ s ∈ hs, Same s m last) ∧ ∃ ds', D.holds last ds' ∧ ∀ s ∈ ds', Fresh G m last ds s

set_option maxRecDepth 65536 in
/-- The chain is at X10, the block at X11, the transaction at X12, and the view at X13. X14 is
false, because the transaction is in a block. -/
theorem leads_calcLock (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D (r 10) seen active) (here : seen l) (code : SequenceCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 40)] ([(r 13, 8)] ++ (hs ++ ds)) (depth + 224)
      (lockCost G D tx))
    (deep : D.deep ≤ depth) (deep' : G.deep + 72 ≤ depth)
    (able : ∀ s ∈ hs ++ ds, Able G S s) (apart : ∀ s ∈ hs ++ ds, Away s [(r 13, 8)])
    (far : ∀ s ∈ ds, Away s hs)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (view : Shown G.p.readable 8 (r 13, 8)) (map : readLE m (r 13) 8 = p)
    (coins : BlockCoins G S V m p bs txs hs t n) (holds : D.holds m ds)
    (node : ChainAt G S (r 11) (h :: l)) (more : l ≠ []) (block : r 14 = 0#64)
    (one : bs[i]? = some (r 12)) (two : txs[i]? = some tx)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, (t.entry o).isSome ∧ t.heightAt o ≤ l.length)
    (low : l.length + 65536 ≤ 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64ConnectSequenceBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectSequenceBase, r, m⟩ ([(r 2 + 8#64, 40)] ++ (hs ++ ds))
        (lockCost G D tx)
        (LockResult G S V D m p bs txs hs ds t n (t.lockOf (active 2#64 l) l tx))) := by
  have pool := ready.pool able apart (n := 224) (by omega) rfl
  have ready' := ready.known
  have thread_ := ready.thread
  have rt := lib.rt
  have own' := node.1.own
  have shown' := node.1.shown
  have type : Within S.I (0x508d80#64, 48) := gl.lock.own
  have size : readLE S.start 0x508d80#64 8 = 16#64 := gl.lock.read 0 8 16 (by decide)
  clear ready able apart
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩ := code
  go_start 224
  replace now := now.widen (hs := hs ++ ds)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away : Separate [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 40)] [(r 13, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  unfold lockCost at *
  go_run
  have was := pool
  have able := now.able
  go_keep pool rt.newObject _ _ _ 16 8 with v heap ⟨fresh, obj, zeros⟩
  replace pool := pool.cons_stores was able (by region) fresh
  clear was able
  go_run
  obtain ⟨coinPool, statePool⟩ := pool.split
  refine leads_askDeployment (ds := ds) (ks := hs) (hl := l) states now statePool coinPool far
    (states.same holds fun s mem => bytes s (List.mem_append_right _ mem)) ?_ ?_ here ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    go_next q last ⟨coinPool, same, ⟨ds', holds', statePool, far', more'⟩, error, on⟩
    have clear : Away (v 10, 16) [(r 2 + 18446744073709551392#64, 224), (r 2 + 8#64, 40),
      (r 13, 8)] := by region
    obtain ⟨clear', clear'', -⟩ := id away
    simp only [List.cons_append, List.nil_append] at clear' clear''
    have old := now.news (.head _)
    have saved : LockSaved r (v 10) p last := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have lock : SequenceLockAt last (v 10) (-1, -1) := by
      refine ⟨?_, ?_⟩ <;> simp only [readMemory]
      all_goals decide
    have three : ((q 10 &&& 255#64) + 18446744073709551613#64).toNat < 1 ↔ active 2#64 l := by
      rw [← on, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_and]
      have : (q 10).toNat &&& (255#64).toNat ≤ 255 := Nat.and_le_right
      simp only [BitVec.toNat_ofNat] at this ⊢
      omega
    go_run 0x86
    refine leads_lockBody (k := tx.body.inputs.val.length * (3 * G.fee + 176)) (hs := hs)
      (ks := ds') (on := active 2#64 l) lib sort gl deep' le_rfl frame args obj clear away view link
      thread_ node more one two many pos known low
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
        now.cheaper (by omega), coinPool.join statePool,
        coins.same lib.maps fun s mem => ?_⟩ saved lock ?_ ?_ ?_ ?_
      fun v last' state lock' same' at10 error' => ?_
    case refine_6 =>
      obtain ⟨-, now, pool, coins⟩ := state
      refine ⟨error', at10 ▸ lock', at10 ▸ obj, at10 ▸ now.news (.head _), coins, ?_, ds',
        states.same holds' ?_, ?_⟩
      · exact fun s mem => same_trans (same_trans (bytes s (List.mem_append_left _ mem))
          (same s mem)) (same' s (List.mem_append_left _ mem))
      · exact fun s mem => same' s (List.mem_append_right _ mem)
      · exact fun s mem => (more' s mem).last (pool.held s (List.mem_append_right _ mem))
    · exact same_trans (bytes s (List.mem_append_left _ mem)) (same s mem)
    all_goals simp only [↓readPut]
    simp only [three]
  case refine_2 =>
    simp only [↓readPut]
    exact node.2.1
  case refine_3 =>
    simp only [↓readPut]
    decide
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain

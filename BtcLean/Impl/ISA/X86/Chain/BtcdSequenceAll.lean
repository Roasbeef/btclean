import BtcLean.Impl.ISA.X86.Chain.BtcdSequenceBody
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentStates

/-!
  # btcd's calcSequenceLock on x86-64

  Checked claims:
  * `leads_calcLock`: `calcSequenceLock` returns the pair of `calculateSequenceLocks` for the
    heights of the coins in the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins ChainAt CoinMapView Fresh Given Separate
  same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {r : Nat → Word}
  {m : Memory} {hs ds : List (Word × Nat)} {n i depth : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {tx : Tx} {t : CoinTable} {h : BlockHeader} {l : List BlockHeader}
  {active : Word → List BlockHeader → Prop} [Decidable (active 2#64 l)]
  {g : Flags} {fs : Word}

/-- The function takes at most this much from the heap. -/
def lockCost (G : Program) (D : DeploymentView) (tx : Tx) : Nat :=
  G.fee + D.cost + tx.body.inputs.val.length * (3 * G.fee + 176)

/-- The result of `calcSequenceLock`. -/
def LockResult (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView) (m : Memory)
    (p : Word) (bs : List Word) (txs : List Tx) (hs ds : List (Word × Nat)) (t : CoinTable)
    (n : Nat) (pair : Int × Int) (q : Nat → Word) (last : Memory) : Prop :=
  q 3 = 0#64 ∧ SequenceLockAt last (q 0) pair ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 16) ∧
    Fresh G.base m last [] (q 0, 16) ∧ BlockCoins G.base S V last p bs txs hs t n ∧
    (∀ s ∈ hs, Same s m last) ∧ ∃ ds', D.holds last ds' ∧ ∀ s ∈ ds', Fresh G.base m last ds s

set_option maxRecDepth 65536 in
/-- The chain is at RAX, the block at RBX, the transaction at RCX, and the view at RDI. RSI is
false, because the transaction is in a block. -/
theorem leads_calcLock (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D (r 0) active) (code : SequenceCode G.p m)
    (ready : Ready G S r m [(r 4 + 8#64, 40)] ([(r 7, 8)] ++ (hs ++ ds)) (depth + 224)
      (lockCost G D tx))
    (deep : D.deep ≤ depth) (deep' : G.deep + 72 ≤ depth)
    (able : ∀ s ∈ hs ++ ds, Able G.base S s) (apart : ∀ s ∈ hs ++ ds, Away s [(r 7, 8)])
    (far : ∀ s ∈ ds, Away s hs)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (view : Shown (reads G.p) 8 (r 7, 8)) (map : readLE m (r 7) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (holds : D.holds m ds)
    (node : ChainAt G.base S (r 3) (h :: l)) (more : l ≠ []) (block : r 6 = 0#64)
    (one : bs[i]? = some (r 1)) (two : txs[i]? = some tx)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, (t.entry o).isSome ∧ t.heightAt o ≤ l.length)
    (low : l.length + 65536 ≤ 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64ConnectSequenceBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectSequenceBase, r, g, m, fs⟩ ([(r 4 + 8#64, 40)] ++ (hs ++ ds))
        (lockCost G D tx)
        (LockResult G S V D m p bs txs hs ds t n (t.lockOf (active 2#64 l) l tx))) := by
  have pool := ready.pool able apart (n := 232) (by omega) rfl
  have ready' := ready.known
  have thread_ := ready.thread
  have rt := lib.rt
  have own' := node.1.own
  have shown' := node.1.shown
  have type : Within S.I (0xa30460#64, 48) := gl.lock.own
  have size : readLE S.start 0xa30460#64 8 = 16#64 := gl.lock.read 0 8 16 (by decide)
  clear ready able apart
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩ := code
  xgo_start 224
  replace now := now.widen (hs := hs ++ ds)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away : Separate [(r 4 + 18446744073709551384#64, 232), (r 4 + 8#64, 40)] [(r 7, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  unfold lockCost at *
  xgo_run
  have was := pool
  have able := now.able
  xgo_keep pool rt.newObject _ _ _ _ _ 16 8 with v heap ⟨fresh, obj, zeros⟩
  replace pool := pool.cons_stores was able (by region) fresh
  clear was able
  xgo_run
  obtain ⟨coinPool, statePool⟩ := pool.split
  refine leads_askDeployment (ds := ds) (ks := hs) (hl := l) states now statePool coinPool far
    (states.same holds fun s mem => bytes s (List.mem_append_right _ mem)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?rest
  case rest =>
    xgo_next q last ⟨coinPool, same, ⟨ds', holds', statePool, far', more'⟩, error, on⟩
    have clear : Away (v 0, 16) [(r 4 + 18446744073709551384#64, 232), (r 4 + 8#64, 40),
      (r 7, 8)] := by region
    obtain ⟨clear', clear'', -⟩ := id away
    simp only [List.cons_append, List.nil_append] at clear' clear''
    have old := now.news (.head _)
    have saved : LockSaved r (v 0) p last := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    have lock : SequenceLockAt last (v 0) (-1, -1) := by
      refine ⟨?_, ?_⟩ <;> simp only [readMemory]
      all_goals decide
    have three : ((q 0 &&& 255#64) + 18446744073709551613#64).toNat < 1 ↔ active 2#64 l := by
      rw [← on, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_and]
      have : (q 0).toNat &&& (255#64).toNat ≤ 255 := Nat.and_le_right
      simp only [BitVec.toNat_ofNat] at this ⊢
      omega
    xgo_run 0x86
    refine leads_lockBody (k := tx.body.inputs.val.length * (3 * G.fee + 176)) (hs := hs)
      (ks := ds') (on := active 2#64 l) lib sort gl deep' le_rfl frame args obj clear away view link
      thread_ node more one two many pos known low
      ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, header⟩,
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
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain

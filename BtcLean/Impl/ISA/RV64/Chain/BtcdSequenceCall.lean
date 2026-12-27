import BtcLean.Impl.ISA.RV64.Chain.BtcdSequenceAll
import BtcLean.Impl.ISA.RV64.Chain.Go.Stay

/-!
  # A call of btcd's calcSequenceLock on RV64

  Checked claims:
  * `leads_callLock`: the call as a step of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {A : Activation}
  {r : Nat → Word} {m m' : Memory} {sp v b p a chain : Word} {depth k n i : Nat}
  {w lv new hs ds ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {h : BlockHeader} {l : List BlockHeader} {post : State → Prop}
  {active : Word → List BlockHeader → Prop} {seen : List BlockHeader → Prop}
  [Decidable (active 2#64 l)]

/-- What the caller knows after the call. The ranges `ks` stay as they are. -/
def LockedCall (G : Program) (S : Given) (V : CoinMapView) (D : DeploymentView) (A : Activation)
    (sp : Word) (lv hs ds ks : List (Word × Nat)) (m : Memory) (p : Word) (bs : List Word)
    (txs : List Tx) (t : CoinTable) (n : Nat) (pair : Int × Int) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Pool G S A sp lv ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ Pool G S A sp lv hs heap ∧
    BlockCoins G S V heap p bs txs hs t n ∧ (∀ s ∈ hs, Fresh G A.mem heap hs s) ∧
    (∃ ds', D.holds heap ds' ∧ Pool G S A sp lv ds' heap ∧ (∀ s ∈ ds', Away s (hs ++ ks)) ∧
      ∀ s ∈ ds', Fresh G A.mem heap ds s) ∧
    q 11 = 0#64 ∧ SequenceLockAt heap (q 10) pair ∧ Owned G.p.readable G.p.writable 8 (q 10, 16)

/-- `calcSequenceLock` for the transaction with the number `i`. -/
theorem leads_callLock (lib : CoinRuntime G V) (sort : SortLibrary G) (gl : SequenceInputs G S)
    (states : DeploymentStates G S D chain seen active) (here : seen l)
    (now : Now G S A sp depth w lv new k m) (pool : Pool G S A sp lv hs m)
    (dpool : Pool G S A sp lv ds m) (other : Pool G S A sp lv ks m)
    (far : ∀ s ∈ hs, Away s ks) (off : ∀ s ∈ ds, Away s (hs ++ ks)) (code : SequenceCode G.p m')
    (coins : BlockCoins G S V m' p bs txs hs t n) (holds : D.holds m ds) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (many : tx.body.inputs.val.length < 2 ^ 31)
    (pos : 0 < tx.body.inputs.val.length)
    (known : ¬tx.Coinbase → ∀ o ∈ tx.body.spends, (t.entry o).isSome ∧ t.heightAt o ≤ l.length)
    (low : l.length + 65536 ≤ 2 ^ 31) (node : ChainAt G S a (h :: l)) (more : l ≠ [])
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = chain) (at11 : r 11 = a) (at12 : r 12 = b)
    (at13 : r 13 = v) (at14 : r 14 = 0#64) (deep : D.deep + 224 ≤ depth)
    (deep' : G.deep + 296 ≤ depth) (sub : Covered [(sp + 8#64, 40)] w)
    (use : Covered [(sp + 8#64, 40)] lv) (inner : Covered w lv) (own : Covered [(v, 8)] lv)
    (cheap : lockCost G D tx ≤ k) (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 40))
    (view : Shown G.p.readable 8 (v, 8)) (map : readLE m' v 8 = p)
    (clear : Away (sp + 8#64, 40) [(v, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w lv new k m' →
      Now G S A sp depth w lv new (k - lockCost G D tx) heap → Still S.I S.start heap →
      Spares lv [(sp + 8#64, 40)] m' heap →
      LockedCall G S V D A sp lv hs ds ks m p bs txs t n (t.lockOf (active 2#64 l) l tx) q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64ConnectSequenceBase, r, m'⟩ post := by
  subst top at10 at11 at12 at13
  have both := pool.join dpool
  have ready := now.ready_pool both stores link rfl thread sub use own
    (show depth - 224 + 224 ≤ depth by omega) cheap ⟨by simpa using clear, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 40)]) (cost := lockCost G D tx) (out := fun q heap =>
    LockResult G S V D m' p bs txs hs ds t n (t.lockOf (active 2#64 l) l tx) q heap ∧
      ∀ s ∈ hs, Fresh G m' heap hs s) now both other ?_
    ((leads_calcLock lib sort gl states here code ready (by omega) (by omega) both.able ?_ ?_ args
      view map coins (states.same holds (dpool.same inner stores)) node more at14 one two many pos
      known low).mono fun t back => { back with out := ⟨back.out, back.stay (sp := r 2) pool.able
        fun s mem => ready.shown s ?_⟩ })
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  case refine_1 =>
    exact fun s mem => (List.mem_append.mp mem).elim (far s) fun mem q one =>
      off s mem q (List.mem_append_right _ one)
  case refine_2 => exact (both.less own).away
  case refine_3 => exact fun s mem q one => off s mem q (List.mem_append_left _ one)
  case refine_4 mem => exact List.mem_append_right _ (List.mem_append_left _ mem)
  obtain ⟨renew, other, same, ⟨error, lock, owned, -, coins, -, ds', holds, fresh⟩, stay⟩ := out
  have wide := (now.with_pool pool).stores (stores.mono fun _ => List.mem_append_left _)
  have away := fun s mem => wide.away (fresh s mem)
    (fun q one => ⟨q, List.mem_append_right _ one, .refl⟩) fun s mem q one =>
      off s mem q (List.mem_append_left _ one)
  obtain ⟨all, far', fresh'⟩ := renew (hs ++ ds') fun s mem => (List.mem_append.mp mem).elim
    (fun mem => (stay s mem).more fun _ => List.mem_append_left _)
    fun mem => (fresh s mem).more fun _ => List.mem_append_right _
  obtain ⟨pool', dpool'⟩ := all.split
  refine next q heap top thread was after still spares ⟨other, same, pool', coins,
    pool'.fresh _, ⟨ds', holds, dpool', fun s mem q one => ?_, fun s mem => ?_⟩, error, lock,
    owned⟩ frozen
  · exact (List.mem_append.mp one).elim (away s mem q) (far' s (List.mem_append_right _ mem) q)
  · exact fun x hit => ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1, (fresh s mem x hit).2.2.1,
      fun use => (fresh s mem x hit).2.2.2 (was.live x use)⟩

end BtcLean.Impl.ISA.RV64.Chain

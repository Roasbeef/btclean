import BtcLean.Impl.ISA.RV64.Chain.Connect.HeightsGrow
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunFault
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite

/-!
# The vector of heights in the loop of `ConnectBlock`

Checked claims:

* `runHeights`: the function gives the vector one cell for each input of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {C : ConnectContext} {K F F' : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i fees cost total : Nat} {txs : List Tx} {tx : Tx}
  {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

/-- The room that the vector of heights may need for a transaction. -/
def heightRoom (tx : Tx) : Nat := units (8 * tx.body.inputs.val.length)

/-- The number of cells between the start and the end. -/
private theorem heights_count (small : len < 2 ^ 61) :
    BitVec.sshiftRight (a + BitVec.ofNat 64 (4 * len) - a) 2 = BitVec.ofNat 64 len := by
  have := heights_between (a := a) (Nat.zero_le len) small
  rwa [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at this

/-- A returned block without bytes at the null address is no block. -/
private theorem no_block {S : List (Word × Nat)} {k : Nat}
    (h : Since H [(0#64, 4 * 0)] S k m heap) : Since H [] S k m heap := by
  refine ⟨fun x own gap => h.keeps x own ?_, fun x own _ => h.used x own ?_,
    fun a n pos nonzero live _ => h.blocks a n pos nonzero live (by simpa using nonzero), h.room⟩
  · exact List.forall_mem_cons.mpr ⟨Nat.zero_le _, gap⟩
  · exact List.forall_mem_singleton.mpr (Nat.zero_le _)

/-- The size of the cells. -/
private theorem heights_size : BitVec.ofNat 64 len <<< 2 = BitVec.ofNat 64 (4 * len) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 len = x
  bv_decide

set_option maxRecDepth 65536 in
/-- The function changes the size of the vector of heights to the number of inputs. -/
theorem runHeights (cover : lib.Covers (heapLibrary H)) (moves : lib.Covers (moveLibrary p))
    (site : RunSite p lib r C K txs e rest b m) (fit : TxFit tx) (object : TxAt p a tx heap)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : spent + heightRoom tx ≤ total)
    (state : EmptyState p H (txState r) heap) (u16 : u 16 = r 2 - 4208#64)
    (now : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2052#64, u, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 2110#64 ∧ t.regs 11 = readLE t.mem a 8 ∧
        t.regs 13 = readLE t.mem (a + 8#64) 8 ∧ EmptyState p H (txState r) t.mem ∧ ∃ s n,
          RunState V lib cell r C K F m a i cost fees coins (spent + heightRoom tx) F'
            { o with heights := s, room := n } tx.body.inputs.val.length t.regs t.mem := by
  have stack := site.stack
  obtain ⟨⟨listShown, listFixed⟩, start, first, last, room, rows⟩ := id object.inputs
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ :=
    (site.inverses.frozen now.memory.over.same).words
  have count := fit.many
  unfold largeLimit at count
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  obtain ⟨own, taken, begin_, end_, edge, fits, small, array, live, gap⟩ := id now.memory.heights
  unfold largeLimit at small
  have code' := connectChecks_loaded (now.saved.code .connectBlock)
  have enough : ∀ n, n ≤ 8 * tx.body.inputs.val.length → units n ≤ heightRoom tx := fun n le => by
    unfold heightRoom units
    omega
  rv_run code' 300
  rw [heights_count (by omega), add_sub_cancel_word, count_rows (k := 13)
    (i := 5675921253449092805) (n := tx.body.inputs.val.length) (by decide) (by omega),
    toNat_small (a := len) (by omega), toNat_small (a := tx.body.inputs.val.length) (by omega)]
  refine leads_branch (fun less => ?_) fun more => ?_
  · have drops := connectDrops_loaded (now.saved.code .connectBlock)
    have place := now.saved.heights
    have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
    have away (part : Part (r 2 - 7312#64, 4192) (r 2 - 1051696#64, 1051696)) :
        Apart (r 2 - 7312#64, 4192) o.heightBlock :=
      ((now.memory.over.away _ (.head _) _ (List.mem_append_right _ (.head _))).mono_right part).symm
    replace away := away (by region)
    have more : heightsSize len (tx.body.inputs.val.length - len) ≤
        8 * tx.body.inputs.val.length := by
      unfold heightsSize
      omega
    obtain ⟨k, room'⟩ := now.memory.over.room all few
    rv_run drops
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64ConnectBlockBase + 5202#64 := by subst regs'; rfl
    have w2 : w 2 = r 2 - 3120#64 := by subst regs'; rv_fact
    have w10 : w 10 = r 2 - 2176#64 := by subst regs'; rv_fact
    have w11 : w 11 = BitVec.ofNat 64 (tx.body.inputs.val.length - len) := by
      subst regs'
      rv_fact
      exact BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
    have regs : Keeps runKept w u := by subst regs'; rv_keeps
    clear regs'
    have call := leads_heightsGrow (r := w) (n := tx.body.inputs.val.length - len)
      (c := r 2 - 2176#64) now.saved.host now.saved.grows cover moves (by rw [w1]; decide)
      (by rw [w2]; region) (by rw [w2]; exact taken_part mine (by region)) now.memory.heights
      (by rw [w2]; region) (by rw [w2, BitVec.sub_sub]; exact away) (by omega)
      (by unfold largeLimit; omega) ⟨k + (heightRoom tx - units (heightsSize len
        (tx.body.inputs.val.length - len))), by
          have := enough _ more
          rw [Nat.add_assoc, Nat.sub_add_cancel this]
          exact V.room_heap room'⟩ w10 w11
    refine leads_handed call now.saved.host.keep ?_
    rw [w1, w2]
    rw [BitVec.sub_sub]
    rintro q out top saved - ⟨s, n, heights, place', step⟩ still
    rw [Nat.add_sub_cancel' (Nat.le_of_lt less)] at heights
    obtain ⟨gone, old, step⟩ : ∃ gone, (∀ g ∈ gone, g = o.heightBlock ∧ 0 < g.2) ∧
        Since H gone [(r 2 - 2176#64, 24), (r 2 - 7312#64, 4192)] (heightRoom tx) heap out := by
      replace step := step.less (enough _ more)
      rcases live with ⟨none, null⟩ | ⟨pos, _⟩
      · rw [none, null] at step
        exact ⟨[], by simp, no_block step⟩
      · exact ⟨_, List.forall_mem_singleton.mpr ⟨rfl, Nat.mul_pos (by decide) pos⟩, step⟩
    have copy : Copy heap out (txState r) (txState r) 72 :=
      keeps_copy step.keeps state.fresh.taken (List.forall_mem_append.mpr ⟨fun g mem => by
        rw [(old g mem).1]
        exact ((now.memory.over.away _ (.head _) _ (List.mem_append_right _
          (.head _))).mono_right txState_part), by
        rv_each ⟨show Apart _ (r 2 - 496#64, 72) by region, show Apart _ (r 2 - 496#64, 72) by
          region⟩⟩)
    have next := now.resize step old still (by
      rv_each ⟨.inl trivial, .inr (scratch_calls (by region))⟩) heights
      (place'.imp_left fun ⟨one, two⟩ => by rw [one, two]) (w := w) (fun k mem => regs k mem)
    replace next := next.turn (next.regs.after (kept_call (top.trans w2.symm) saved))
    have mine' : H.Owned out (r 2 - 1051696#64) 1051696 := next.memory.over.mine _ (.head _)
    have object' := object.frozen still
    have header := fixed_copy still listFixed
    have first' : readLE out a 8 = start := by rv_fact
    have last' : readLE out (a + 8#64) 8 =
      start + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) := by rv_fact
    obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id next.regs
    have drops := connectDrops_loaded (next.saved.code .connectBlock)
    rv_run drops
    exact .done ⟨rfl, by rv_fact, by rv_fact, state.copied copy (taken_part mine' txState_part), s,
      n, next.turn (next.regs.after (by dsimp only; rv_keeps))⟩
  · rv_run code' 300
    rw [toNat_small (a := len) (by omega), toNat_small (a := tx.body.inputs.val.length) (by omega)]
    refine leads_branch (fun enough => ?_) fun less => ?_
    · obtain rfl : len = tx.body.inputs.val.length := by omega
      refine .done ⟨rfl, by rv_fact, by rv_fact, state, o.heights, o.room, ?_⟩
      exact (now.turn (now.regs.after (by dsimp only; rv_keeps))).less (Nat.le_add_right _ _)
    · rv_run code' 300
      rw [heights_size, ite_eq_right fun eq => less (by
        have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
        rw [toNat_small (by omega), toNat_small (by omega)] at this
        omega)]
      have bound : tx.body.inputs.val.length ≤ o.room := by omega
      rv_run code' 300
      refine leads_pause (known := fun mid => Changes [(r 2 - 2176#64 + 8#64, 8)] heap mid ∧
        readLE mid (r 2 - 2176#64 + 8#64) 8 = o.heights +
          BitVec.ofNat 64 (4 * tx.body.inputs.val.length) ∧ TxAt p a tx mid ∧
            readLE mid a 8 = start ∧ readLE mid (a + 8#64) 8 = start +
              BitVec.ofNat 64 (104 * tx.body.inputs.val.length))
        ⟨by region, by rv_fact, object, by rv_fact, by rv_fact⟩ ?_
      rintro mid ⟨stores, value, object, first', last'⟩
      have still := changes_frozen (p := p) stores (by simpa using by region)
      obtain ⟨heights, step⟩ := now.memory.heights.resized bound stores value
      have copy : Copy heap mid (r 2 - 496#64) (r 2 - 496#64) 72 :=
        changes_copy stores (by simpa using by region)
      have next := now.resize (step.less (Nat.zero_le (heightRoom tx))) (by simp) still (by simp)
        heights (.inl rfl) (w := u) fun _ _ => rfl
      have mine : H.Owned mid (r 2 - 1051696#64) 1051696 := next.memory.over.mine _ (.head _)
      exact .done ⟨rfl, by rv_fact, by rv_fact, state.copied copy (taken_part mine txState_part), _,
        _, next.turn (next.regs.after (by dsimp only; rv_keeps))⟩

end BtcLean.Impl.ISA.RV64.Chain

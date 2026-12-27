import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextFinal
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextHeight
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextWitness

/-!
  # The rules behind the header in btcd's checkBlockContext on RV64

  Checked claims:
  * `leads_contextBody`: with a time for the lock times, the function checks `BodyContext`.
  * `leads_contextTime`: the function takes the median time if the first deployment is active,
    and otherwise the time of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {e csv segwit : Nat} {b : BtcLean.Block}
  {p : PowParams} {v : HeaderVersionParams} {h' : BlockHeader} {l : List BlockHeader}

/-- The first word of the error tells whether the block meets the rules. After an accepted
block, the caches are right. -/
def ContextBodyVerdict (G : Program) (c : SanityCall) (rule : Prop) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Verdict rule (q 10) ∧ (rule → ∃ new, NewCaches G c.A.mem c.hs c.bs c.txs new heap)

/-- This pays for the last parts of the function. -/
def contextBodyCost (G : Program) (txs : List Tx) : Nat :=
  11 * G.fee + 34 + (witnessCost G txs + 4 * G.fee)

/-- It pays for the error that prints an id. -/
private theorem idCost_le {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    idCost G tx + 2 * G.fee ≤ contextBodyCost G txs + e := by
  have := idsCost_mem (G := G) mem
  rw [contextBodyCost, witnessCost, calcCost, storeCost]
  omega

private theorem half_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n >>> 0)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The registers X7 and X8 have the time at `0x2f5b14`. -/
theorem leads_contextBody (libs : BlockContextLibs G S)
    (state : Deployment G S (c.r 10) (c.r 12) 3#64 (segwit ≤ l.length + 1))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.r 11) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) (net : NetworkAt G S (c.r 10) p)
    (versions : VersionsAt S (readLE S.start (c.r 10 + 48#64) 8) v)
    (new : v.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion)
    (list : ChainAt G S (c.r 12) (h' :: l)) {time : Nat} (soon : time < 2 ^ 62)
    {more : List (Word × Nat)} {r : Nat → Word} {m : Memory}
    (st : BlockContextState G S c more (contextBodyCost G c.txs + e) r m) (at7 : r 7 = 0#64)
    (at8 : r 8 = BitVec.ofNat 64 (time + epoch)) :
    Leads G.p G.lib ⟨0x2f5b14#64, r, m⟩ (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩
      c.A.writes c.A.cost
        (ContextBodyVerdict G c (BodyContext b (l.length + 1) time v.bip34Height segwit))) := by
  obtain ⟨now, boxes, ⟨jumps, work, header, context, points, time_, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shown := list.1.shown
  have own := list.1.own
  have height := list.1.height
  have low := list.1.low
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨list, count, cap, _⟩
  go_run 234
  have next : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l.length)) + 1#64 =
      BitVec.ofNat 64 (l.length + 1) := by
    rw [height_signed (by omega), BitVec.ofNat_add]
  rw [next] at jumps work header context points time_ code witness merkle sizes ⊢
  have whole : BodyContext b (l.length + 1) time v.bip34Height segwit ↔
      (∀ tx ∈ c.txs, FinalAt tx (l.length + 1) time) ∧
        (v.bip34Height ≤ l.length + 1 →
          coinbaseHeightPrefix (l.length + 1) <+: b.firstScriptSig) ∧
        WitnessPart b (l.length + 1) segwit := by
    rw [same]
    exact ⟨fun ⟨one, two, three, four⟩ => ⟨one, two, fun at_ => ⟨three at_, four at_⟩⟩,
      fun ⟨one, two, both⟩ => ⟨one, two, fun at_ => (both at_).1, fun at_ => (both at_).2⟩⟩
  have few := box.count.small
  have bound := count_le_size b
  have fail (no : ¬BodyContext b (l.length + 1) time v.bip34Height segwit) {q : Nat → Word}
      {heap : Memory} (table : q 10 = ruleErrorTable) :
      ContextBodyVerdict G c (BodyContext b (l.length + 1) time v.bip34Height segwit) q heap :=
    ⟨.no no table, fun yes => absurd yes no⟩
  refine leads_contextFinal (a := S.data (c.r 11 + 72#64)) (e := contextBodyCost G c.txs + e)
    (height := l.length + 1) (time := time) (more := more) (i := 0) libs room (same ▸ box.txs)
    (same ▸ at_bs) (same ▸ few) (fun tx mem => ?_) (fun tx mem => idCost_le mem) low soon
    (Nat.zero_le _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp) (fun no q heap error => ?_)
    fun final q heap st level at5 => ?_
  · have := tx_size_le (same ▸ mem)
    have := b.strippedSize_le_size
    omega
  · context_state
  · rw [same]
    tx_fact
  · simp only [readMemory]
    exact half_word low
  · tx_fact
  · tx_fact
  · tx_fact
  · tx_fact
  · simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
  · rw [same]
    tx_fact
  · exact error.mono fun s back => back.imp fun q heap table =>
      fail (fun all => no (whole.mp all).1) table
  refine leads_contextHeight (e := witnessCost G c.txs + 4 * G.fee + e) (p := p) (more := more)
    (v := v) libs room box net versions low new txs base
    (st.cheaper (by rw [contextBodyCost]; omega)) level at5
    (fun no s back => back.imp fun q heap table => fail (fun all => no (whole.mp all).2.1) table)
    fun height q heap st at10 => ?_
  refine (leads_contextWitness libs state room box same at_bs size txs base null st at10).mono
    fun s back => back.imp fun q heap ⟨verdict, new⟩ => ?_
  have rest : BodyContext b (l.length + 1) time v.bip34Height segwit ↔
      WitnessPart b (l.length + 1) segwit :=
    whole.trans ⟨fun all => all.2.2, fun last => ⟨final, height, last⟩⟩
  rw [ContextBodyVerdict, rest]
  exact ⟨verdict, new⟩

set_option maxRecDepth 65536 in
/-- The function asks for the first deployment at `0x2f5ada`. -/
theorem leads_contextTime (libs : BlockContextLibs G S)
    (state : Deployment G S (c.r 10) (c.r 12) 2#64 (csv ≤ l.length + 1))
    (state' : Deployment G S (c.r 10) (c.r 12) 3#64 (segwit ≤ l.length + 1))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.r 11) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) (net : NetworkAt G S (c.r 10) p)
    (versions : VersionsAt S (readLE S.start (c.r 10 + 48#64) 8) v)
    (new : v.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion)
    (list : ChainAt G S (c.r 12) (h' :: l)) {more : List (Word × Nat)} {r : Nat → Word}
    {m : Memory}
    (st : BlockContextState G S c more (4 * G.fee + 176 + (contextBodyCost G c.txs + e)) r m) :
    Leads G.p G.lib ⟨0x2f5ada#64, r, m⟩ (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩
      c.A.writes c.A.cost
        (ContextBodyVerdict G c (BodyContext b (l.length + 1)
          (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
            v.bip34Height segwit))) := by
  have body {time : Nat} (soon : time < 2 ^ 62) {e : Nat} {more : List (Word × Nat)}
      {r : Nat → Word} {m : Memory}
      (st : BlockContextState G S c more (contextBodyCost G c.txs + e) r m) :=
    leads_contextBody (p := p) (v := v) libs state' room box same at_bs size txs base null net
      versions new list soon st
  obtain ⟨now, boxes, ⟨jumps, work, header, context, points, time_, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shown := box.msg.header.shown
  have own := box.msg.header.own
  have nanos := box.msg.header.nanos
  have seconds := box.msg.header.time
  go_run
  go_boxes state.state with q heap ⟨fine, active⟩
  go_run
  replace active := eq_comm.trans active
  by_cases on : csv ≤ l.length + 1
  · rw [ite_eq_left (active.mpr on), ite_eq_left on]
    go_run
    go_boxes leads_medianTime (h := h') (l := l) libs.witness.rt libs.witness.sort jumps header
      libs.witness.types libs.tables libs.globals with q heap ⟨wall, ext, loc⟩
    · exact ⟨list, (ite_eq_right (by cases ·)).symm⟩
    have middle : medianTimePast (h' :: l) < 2 ^ 32 := by
      obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h' :: l) (by simp)
      exact eq ▸ x.time.toNat_lt
    go_run 164
    exact body (by omega) (e := e) (more := more) (by context_state) (by tx_fact) (by tx_fact)
  · rw [ite_eq_right (active.not.mpr on), ite_eq_right on]
    have := b.header.time.toNat_lt
    exact body (by omega) (e := 3 * G.fee + 176 + e) (more := more) (by context_state) (by tx_fact)
      (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain

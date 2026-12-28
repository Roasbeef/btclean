import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckWitness
import BtcLean.Impl.ISA.RV64.Chain.BtcdContextBare
import BtcLean.Impl.ISA.RV64.Chain.Go.Unsigned

/-!
  # The witness rules in btcd's checkBlockContext on RV64

  Checked claims:
  * `leads_contextSigned`: without a signet challenge, the function returns no error.
  * `leads_contextWitness`: from the second question about a deployment on, the function
    checks the witness commitment and the weight if the deployment is active, and otherwise
    that no transaction has witness data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {e height segwit : Nat} {b : BtcLean.Block}

/-- The first word of the error tells whether the block meets the rules. After an accepted
block, the caches are right. The answers about soft forks are always right. -/
def ContextBodyVerdict (G : Program) (D : DeploymentView) (old : List (Word × Nat))
    (c : SanityCall) (rule : Prop) (q : Nat → Word) (heap : Memory) : Prop :=
  Verdict rule (q 10) ∧ (rule → ∃ new, NewCaches G c.A.mem c.hs c.bs c.txs new heap) ∧
    Answers D G c.A.mem old heap

set_option maxRecDepth 65536 in
/-- The end of the function starts at `0x2fb65c`. A network without a signet challenge has
nothing more to check. -/
theorem leads_contextSigned {p : PowParams} {rule : Prop}
    (room : BlockContextRoom G c) (net : NetworkAt G S (c.r 10) p)
    (unsigned : Unsigned G S (c.r 10)) (holds : rule) {more : List (Word × Nat)}
    {r : Nat → Word} {m : Memory} (st : BlockContextState G S D old c more e r m) :
    Leads G.p G.lib ⟨0x2fb65c#64, r, m⟩ (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩
      c.A.writes c.A.cost (ContextBodyVerdict G D old c rule)) := by
  obtain ⟨now, stock, ⟨jumps, work, header, context, points, time, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shown := net.shown
  have field := net.field
  have shown' := unsigned.shown
  have own := unsigned.own
  have nil := unsigned.nil
  generalize ptr : readLE S.start (c.r 10 + 48#64) 8 = a at shown' own nil
  go_run
  exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
    ⟨.yes holds (by tx_fact), fun _ => ⟨more, stock.caches⟩, stock.answers⟩

set_option maxRecDepth 65536 in
/-- The last part of the function starts at `0x2fb58c`. -/
theorem leads_contextWitness (libs : BlockContextLibs G S)
    (state : DeploymentOn G S D (c.r 10) (c.r 12) 3#64 (segwit ≤ height))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.r 11) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) {p : PowParams}
    (net : NetworkAt G S (c.r 10) p) (unsigned : Unsigned G S (c.r 10))
    {more : List (Word × Nat)} {r : Nat → Word} {m : Memory} (st : BlockContextState G S D old c more
      (witnessCost G c.txs + (3 * G.fee + D.cost) + e) r m)
    (at10 : r 10 = c.r 10) :
    Leads G.p G.lib ⟨0x2fb58c#64, r, m⟩ (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩
      c.A.writes c.A.cost (ContextBodyVerdict G D old c (WitnessPart b height segwit))) := by
  obtain ⟨now, stock, ⟨jumps, work, header, context, points, time, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have shown := box.shown
  have own := box.own
  have shown' := box.msg.shown
  have own' := box.msg.own
  have count := box.msg.count.len
  have few := box.msg.count.small
  simp only [BitVec.add_assoc, addLiterals] at count
  go_run
  go_ask state with q heap ⟨fine, active⟩
  go_run
  by_cases on : segwit ≤ height
  swap
  · rw [ite_eq_right (active.not.mpr on)]
    go_run 686
    refine leads_contextBare code still (txs := b.txs.val) (k := 0) (n := b.txs.val.length) ?_
      (by tx_fact) (by omega) few (by tx_fact) (fun bare q top thread => ?_)
      fun plain q top thread => ?_
    · first | exact box.msg.txs | simpa only [↓readPut] using box.msg.txs
    · replace top : q 2 = c.sp := top.trans (by tx_fact)
      replace thread : q 27 = G.thread := thread.trans (by tx_fact)
      refine Leads.mono (contextError_bare (more := more)
        (e := witnessCost G c.txs + e) libs room (by context_state)) fun s back =>
        back.imp fun q heap bad => ⟨.no (mt (witnessPart_off on).mp bare) bad.1,
          fun yes => absurd ((witnessPart_off on).mp yes) bare, bad.2⟩
    · replace top : q 2 = c.sp := top.trans (by tx_fact)
      replace thread : q 27 = G.thread := thread.trans (by tx_fact)
      exact leads_contextSigned (more := more) (e := witnessCost G c.txs + (3 * G.fee) + e) room
        net unsigned ((witnessPart_off on).mpr plain) (by context_state)
  have part : WitnessPart b height segwit ↔
      b.WitnessMalleationChecked segwit height ∧ b.WeightWithinLimit :=
    ⟨fun rule => ⟨rule.1, rule.2 on⟩, fun both => ⟨both.1, fun _ => both.2⟩⟩
  rw [part, ite_eq_left (active.mpr on)]
  have parts : WitnessCode G heap := ⟨jumps, witness, merkle, sizes⟩
  go_run
  refine (fun call => call _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact))
    (?_ : ∀ u : Nat → Word, u 1 = 0x2fb5bc#64 → u 2 = c.sp → u 27 = G.thread → u 10 = c.r 11 →
      Leads G.p G.lib ⟨btcdRV64CheckWitnessBase, u, _⟩ _)
  intro u ret top thread at10
  have check (ready : Ready G S u heap ([(u 2 + 8#64, 8)] ++ boxCells c.bs) (c.hs ++ more)
      (G.deep + 504 + 304) (witnessCost G c.txs))
      (caches : List.Forall₂ (Caches G heap (c.hs ++ more)) c.bs c.txs) :
      Leads G.p G.lib ⟨btcdRV64CheckWitnessBase, u, heap⟩
        (Returned G ⟨btcdRV64CheckWitnessBase, u, heap⟩ ([(u 2 + 8#64, 8)] ++ boxCells c.bs)
          (witnessCost G c.txs) fun q new =>
            Verdict (b.WitnessMalleationChecked segwit height) (q 10) ∧
              (b.WitnessMalleationChecked segwit height →
                ∃ more', NewCaches G heap (c.hs ++ more) c.bs c.txs more' new)) := by
    rw [same] at ready caches ⊢
    exact leads_validateWitness libs.witness parts ready (by rw [top]; region) (at10 ▸ box)
      (at10 ▸ at_bs) size caches txs base null on
  by_cases good : b.WitnessMalleationChecked segwit height
  swap
  · refine leads_stockDrop (ws := [(u 2 + 8#64, 8)]) (d := G.deep + 504 + 304)
      (cost := witnessCost G c.txs) (out := fun q _ => q 10 = ruleErrorTable) now stock
      (fun ready caches => (check ready caches).mono fun t back => back.imp fun q heap out =>
        out.1.2 good) .refl (by region) (by rw [ret]; decide) top thread (by omega)
      (by rw [top]; region) (by rw [top]; region) (List.pairwise_singleton _ _) (by omega) ?_
    rw [top, ret]
    intro q heap top thread now still spares ⟨stock, bad⟩ frozen
    rv_transport frozen
    go_run
    exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
      ⟨.no (fun both => good both.1) (by tx_fact), fun both => absurd both.1 good, stock.answers⟩
  refine leads_stockCall (ws := [(u 2 + 8#64, 8)]) (d := G.deep + 504 + 304)
    (cost := witnessCost G c.txs) (out := fun _ q _ => q 10 = 0#64) now stock
    (fun ready caches => (check ready caches).mono fun t back => back.imp fun q heap ⟨yes, new⟩ =>
      (new good).imp fun _ new => ⟨new, yes.1 good⟩) .refl (by region) (by rw [ret]; decide) top
    thread (by omega) (by rw [top]; region) (by rw [top]; region) (List.pairwise_singleton _ _)
    (by omega) ?_
  rw [top, ret]
  intro new q heap top thread was now still spares ⟨stock, nil⟩ frozen
  rv_transport frozen
  replace skirts := now.skirts
  go_run
  go_stock leads_blockWeight (b := b) with q heap heavy
  · exact box.msg
  go_run
  have weight : b.weight = b.strippedSize * 3 + b.size := rfl
  have bound := b.strippedSize_le_size
  have limit : b.WeightWithinLimit ↔ b.weight ≤ 4000000 := .rfl
  have over : 4000000 < (BitVec.ofNat 64 b.weight).toInt ↔ 4000000 < b.weight :=
    count_lt (a := 4000000) (by decide) (by omega)
  by_cases much : 4000000 < b.weight
  · rw [ite_eq_right (not_le.mpr (over.mpr much))]
    have no : ¬b.WeightWithinLimit := fun fits => absurd (limit.mp fits) (not_le.mpr much)
    exact Leads.mono (contextError_weight (more := more ++ new) (e := e) libs room
      (by context_state)) fun s back => back.imp fun q heap bad =>
        ⟨.no (fun both => no both.2) bad.1, fun both => absurd both.2 no, bad.2⟩
  rw [ite_eq_left (not_lt.mp (over.not.mpr much))]
  have fits : b.WeightWithinLimit := limit.mpr (not_lt.mp much)
  exact leads_contextSigned (more := more ++ new) (e := 3 * G.fee + e) room net unsigned
    ⟨good, fits⟩ (by context_state)

end BtcLean.Impl.ISA.RV64.Chain

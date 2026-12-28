import BtcLean.Impl.ISA.BlockRules.BodyContext
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockWeight
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckWitness
import BtcLean.Impl.ISA.X86.Chain.BtcdContextBare
import BtcLean.Impl.ISA.X86.Chain.Go.Unsigned

/-!
  # The witness rules in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextSigned`: without a signet challenge, the end of the function accepts.
  * `leads_contextWitness`: from the second question about a deployment on, the function
    checks the witness commitment and the weight if the deployment is active. Otherwise it
    rejects witness data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Answers Caches DeploymentView Given NetworkAt NewCaches Pointers TxAt boxCells count_lt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {e height segwit : Nat} {b : BtcLean.Block} {f : Flags} {fs : Word}

/-- The first word of the error tells whether the block meets the rules. After an accepted
block, the caches are right. The answers about soft forks are always right. -/
def ContextBodyVerdict (G : Program) (D : DeploymentView) (old : List (Word × Nat))
    (c : SanityCall) (rule : Prop) (q : Nat → Word) (heap : Memory) : Prop :=
  Verdict rule (q 0) ∧ (rule → ∃ new, NewCaches G.base c.start c.hs c.bs c.txs new heap) ∧
    Answers D G.base c.start old heap

set_option maxRecDepth 65536 in
/-- After the witness rules, the function looks for a signet challenge at `0x7cba54`. -/
theorem leads_contextSigned {p : PowParams} {rule : Prop}
    (room : BlockContextRoom G c) (net : NetworkAt G.base S (c.u 0) p)
    (unsigned : Unsigned G S (c.u 0)) (holds : rule) {more : List (Word × Nat)}
    {r : Nat → Word} {g : Flags} {m : Memory} (st : BlockContextState G S D old c more e r m) :
    Leads G.p G.lib ⟨0x7cba54#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextBodyVerdict G D old c rule)) := by
  context_open room st
  have shown : Shown (reads G.p) 8 _ := net.shown
  have field := net.field
  have shown' := unsigned.shown
  have own := unsigned.own
  have nil := unsigned.nil
  generalize ptr : readLE S.start (c.u 0 + 48#64) 8 = a at shown' own nil
  xgo_run
  clear room
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  xgo_return
  exact ⟨.yes holds (by xtx_fact),
    fun _ => ⟨more, Stock.caches (by xcontext_stock)⟩, Stock.answers (by xcontext_stock)⟩

set_option maxRecDepth 65536 in
/-- The last part of the function starts at `0x7cb92b`. -/
theorem leads_contextWitness (libs : BlockContextLibs G S)
    (state : DeploymentOn G S D (c.u 0) (c.u 1) 3#64 (segwit ≤ height))
    (room : BlockContextRoom G c) (box : BlockBoxAt G S (c.u 3) b) (same : c.txs = b.txs.val)
    (at_bs : ∀ i < b.txs.val.length,
      c.bs[i]? = some (S.data (S.data (c.u 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) {tx : Tx} {rest : List Tx} (txs : b.txs.val = tx :: rest)
    (base : tx.Coinbase) (null : ¬S.I 0#64) {p : PowParams}
    (net : NetworkAt G.base S (c.u 0) p) (unsigned : Unsigned G S (c.u 0))
    {more : List (Word × Nat)} {r : Nat → Word} {g : Flags} {m : Memory}
    (st : BlockContextState G S D old c more
      (witnessCost G c.txs + (3 * G.fee + D.cost) + e) r m)
    (at0 : r 0 = c.u 0) :
    Leads G.p G.lib ⟨0x7cb92b#64, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, c.u, f, c.start, fs⟩ c.writes c.cost
        (ContextBodyVerdict G D old c (WitnessPart b height segwit))) := by
  context_open room st
  have shown := box.shown
  have own := box.own
  have shown' := box.msg.shown
  have own' := box.msg.own
  have count := box.msg.count.len
  have few := box.msg.count.small
  simp only [BitVec.add_assoc, addLiterals] at count
  xgo_run
  xgo_ask state with q heap ⟨fine, active⟩
  xgo_run
  by_cases on : segwit ≤ height
  swap
  · rw [ite_eq_right (active.not.mpr on)]
    xgo_run 992
    refine leads_contextBare code still (n := b.txs.val.length) few b.txs.val (i := 0)
      (by omega) (by xtx_fact) (by xgo_word) ?_ (fun bare q g kept => ?_)
      fun plain q g kept => ?_
    · show Pointers G.base S (TxAt G.base S)
        (S.data (S.data (c.u 3) + 104#64) + 0#64 <<< 3) b.txs.val
      rw [show (0#64 : Word) <<< 3 = 0#64 from rfl, BitVec.add_zero]
      exact box.msg.txs
    · refine Leads.mono (contextError_bare (more := more)
        (e := witnessCost G c.txs + e) libs room (by xcontext_state)) fun s back =>
        back.imp fun q heap bad => ⟨.no (mt (witnessPart_off on).mp bare) bad.1,
          fun yes => absurd ((witnessPart_off on).mp yes) bare, bad.2⟩
    · exact leads_contextSigned (more := more) (e := witnessCost G c.txs + (3 * G.fee) + e)
        room net unsigned ((witnessPart_off on).mpr plain) (by xcontext_state)
  have part : WitnessPart b height segwit ↔
      b.WitnessMalleationChecked segwit height ∧ b.WeightWithinLimit :=
    ⟨fun rule => ⟨rule.1, rule.2 on⟩, fun both => ⟨both.1, fun _ => both.2⟩⟩
  rw [part, ite_eq_left (active.mpr on)]
  xgo_run
  refine (fun call => call _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xgo_side))
    (?_ : ∀ k : Nat → Word, k 4 = c.u 4 + 18446744073709551400#64 →
      k 5 = c.u 4 + 18446744073709551608#64 → k 14 = G.thread → k 46 = 0#64 → k 47 = 0#64 →
      k 0 = c.u 3 → Forward k → Leads G.p G.lib ⟨btcdAMD64CheckWitnessBase, k, _, _, fs⟩ _)
  intro k at4 at5 at14 at46 at47 at0 clear
  have check (g : Flags) (m' : Memory) (parts : WitnessCode G m')
      (ready : Ready G S k m' ([(k 4 + 8#64, 8)] ++ boxCells c.bs) (c.hs ++ more)
        (G.deep + 520 + 312) (witnessCost G c.txs))
      (caches : List.Forall₂ (Caches G.base m' (c.hs ++ more)) c.bs c.txs) :
      Leads G.p G.lib ⟨btcdAMD64CheckWitnessBase, k, g, m', fs⟩
        (Returned G ⟨btcdAMD64CheckWitnessBase, k, g, m', fs⟩ ([(k 4 + 8#64, 8)] ++ boxCells c.bs)
          (witnessCost G c.txs) fun q new =>
            Verdict (b.WitnessMalleationChecked segwit height) (q 0) ∧
              (b.WitnessMalleationChecked segwit height →
                ∃ more', NewCaches G.base m' (c.hs ++ more) c.bs c.txs more' new)) := by
    rw [same] at ready caches ⊢
    exact leads_validateWitness libs.witness parts ready (by rw [at4]; region)
      (at0 ▸ box) (at0 ▸ at_bs) size caches txs base null on
  by_cases good : b.WitnessMalleationChecked segwit height
  swap
  · refine leads_stockDrop (ws := [(k 4 + 8#64, 8)]) (d := G.deep + 520 + 312)
      (cost := witnessCost G c.txs) (out := fun q _ => q 0 = ruleErrorTable) now stock cells
      (fun ready caches => (check _ _
        ⟨witness, merkle, sizes⟩ ready caches).mono fun t back => back.imp fun q heap out =>
        out.1.2 good) (by region) (by region) (by xgo_side) below (by region) (by rw [at4]; region)
      clear at46 at47 at4 at14 (by omega) (by rw [at4]; region) (by rw [at4]; region)
      (List.pairwise_singleton _ _) (by omega) ?_
    rw [at4]
    xgo_next q heap ⟨stock, bad⟩
    xgo_run
    clear room check
    obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
    dsimp only [SanityCall.A] at *
    xgo_return
    exact ⟨.no (fun both => good both.1) (by xtx_fact), fun both => absurd both.1 good,
      Stock.answers (by xcontext_stock)⟩
  refine leads_stockCall (ws := [(k 4 + 8#64, 8)]) (d := G.deep + 520 + 312)
    (cost := witnessCost G c.txs) (out := fun _ q _ => q 0 = 0#64) now stock cells
    (fun ready caches => (check _ _ ⟨witness, merkle, sizes⟩ ready caches).mono
      fun t back => back.imp fun q heap ⟨yes, new⟩ =>
        (new good).imp fun _ new => ⟨new, yes.1 good⟩) (by region)
    (by region) (by xgo_side) below (by region) (by rw [at4]; region) clear at46 at47 at4 at14
    (by omega) (by rw [at4]; region) (by rw [at4]; region) (List.pairwise_singleton _ _)
    (by omega) ?_
  rw [at4]
  intro new
  xgo_next q heap ⟨stock, nil⟩
  have shown : Shown (reads G.p) 8 _ := box.shown
  have own := box.own
  xgo_run
  xgo_stock leads_blockWeight (b := b) with q heap heavy
  · exact box.msg
  xgo_run
  have weight : b.weight = b.strippedSize * 3 + b.size := rfl
  have bound := b.strippedSize_le_size
  have limit : b.WeightWithinLimit ↔ b.weight ≤ 4000000 := .rfl
  have over : 4000000 < (BitVec.ofNat 64 b.weight).toInt ↔ 4000000 < b.weight :=
    count_lt (a := 4000000) (by decide) (by omega)
  by_cases much : 4000000 < b.weight
  · rw [ite_eq_right (not_le.mpr (over.mpr much))]
    have no : ¬b.WeightWithinLimit := fun fits => absurd (limit.mp fits) (not_le.mpr much)
    exact Leads.mono (contextError_weight (more := more ++ new) (e := e) libs room
      (by xcontext_state)) fun s back => back.imp fun q heap bad =>
        ⟨.no (fun both => no both.2) bad.1, fun both => absurd both.2 no, bad.2⟩
  rw [ite_eq_left (not_lt.mp (over.not.mpr much))]
  have fits : b.WeightWithinLimit := limit.mpr (not_lt.mp much)
  exact leads_contextSigned (more := more ++ new) (e := 3 * G.fee + e) room net unsigned
    ⟨good, fits⟩ (by xcontext_state)

end BtcLean.Impl.ISA.X86.Chain

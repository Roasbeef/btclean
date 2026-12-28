import BtcLean.Impl.ISA.RV64.Chain.BlockContextOutcome
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextBody
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextEntry

/-!
  # btcd's checkBlockContext on RV64 with the states of the soft forks

  The function gets a block, the last block of the chain and flags. It checks the header,
  the lock times, the height in the coinbase, the witness commitment and the weight. It asks
  `deploymentState` about two deployments. This changes the maps with the known states.
  `DeploymentStates.on` gives the premises about them.

  Checked claims:
  * `leads_contextStates`: the function returns an answer that `BlockContextOutcome` allows. The
    rules behind the header are `ContextRules`: `BodyContext` without the flag, and
    `bodyContext_iff` connects it with the consensus model. The maps are still right.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs ds : List (Word × Nat)} {D : DeploymentView} {csv segwit : Nat} {b : BtcLean.Block}
  {w₁ w₂ t o f : Word}
  {P : HeaderChainParams} {fast : Bool} {h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- This pays for the check of a block with these transactions. -/
def contextStatesCost (G : Program) (D : DeploymentView) (txs : List Tx) : Nat :=
  50 * G.fee + 1264 + (3 * G.fee + 176 + D.cost + (contextRestCost G D txs + 0))

set_option maxRecDepth 65536 in
/-- checkBlockContext gets the chain, a block, the last block of the chain and the flags. The
first transaction is a coinbase. Bit 0 of the flags skips the rules about lock times and the
coinbase. No input lies at the address zero. The network has no signet challenge. -/
theorem leads_contextStates (libs : BlockContextLibs G S) (code : BlockContextCode G m)
    (logger : Logger G S 0xa87720#64 t o f)
    (state : DeploymentOn G S D (r 10) (r 12) 2#64 (csv ≤ l.length + 1))
    (state' : DeploymentOn G S D (r 10) (r 12) 3#64 (segwit ≤ l.length + 1))
    (ready : Ready G S r m ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs)
      (hs ++ ds) (max D.deep (G.deep + 808) + 208) (contextStatesCost G D b.txs.val))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (box : BlockBoxAt G S (r 11) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G m hs) bs b.txs.val)
    (holds : D.holds m ds) (able : ∀ s ∈ ds, Able G S s) (far : ∀ s ∈ ds, Away s hs) {tx : Tx}
    {rest : List Tx} (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) (null : ¬S.I 0#64)
    (chain : CtxAt G S nodeTable (r 12) (h' :: l)) (flags : r 13 &&& 1#64 = flagWord fast)
    (net : NetworkAt G S (r 10) P.pow) (unsigned : Unsigned G S (r 10))
    (versions : VersionsAt S (readLE S.start (r 10 + 48#64) 8) P.version)
    (checks : Checkpoints G S (r 10) w₁ w₂ good last) (word : readLE m (r 10 + 240#64) 8 = w₁)
    (word' : readLE m (r 10 + 248#64) 8 = w₂) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    Leads G.p G.lib ⟨btcdRV64BlockContextBase, r, m⟩
      (Returned G ⟨btcdRV64BlockContextBase, r, m⟩
        ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs ++ ds)
          (contextStatesCost G D b.txs.val)
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G m hs bs b.txs.val new heap) (q 10) ∧ Answers D G m ds heap) := by
  refine leads_contextEntry code ready args box caches holds state.same able far
    fun room q heap st same same' slot regs => ?_
  rw [← same] at word
  rw [← same'] at word'
  rw [flags] at slot
  generalize eq : contextCall r m bs b.txs.val hs ds (contextStatesCost G D b.txs.val) = c at *
  have cr : c.r = r := by rw [← eq]; rfl
  have ctxs : c.txs = b.txs.val := by rw [← eq]; rfl
  have cbs : c.bs = bs := by rw [← eq]; rfl
  have entry : c.A = ⟨r 2, [(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs ++ ds,
      contextStatesCost G D b.txs.val, m⟩ := by rw [← eq]; rfl
  have chs : c.hs = hs := by rw [← eq]; rfl
  clear same same' ready caches code
  obtain ⟨at10, at11, at12, at13, at14, at15, at16⟩ := regs
  suffices goal : Leads G.p G.lib ⟨0x2fb43e#64, q, heap⟩
      (Returned G ⟨btcdRV64BlockContextBase, c.r, c.A.mem⟩ c.A.writes c.A.cost
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G c.A.mem c.hs c.bs c.txs new heap) (q 10) ∧
              Answers D G c.A.mem ds heap) by
    rwa [entry, cr, chs, cbs, ctxs] at goal
  clear eq entry
  subst cr
  rw [← cbs, ← ctxs] at at_bs
  rw [← ctxs] at st
  obtain ⟨now, stock, ⟨jumps, work, header, context, points, time_, code, witness, merkle, sizes⟩,
    top, thread, back, self, block, node, msg⟩ := st
  have frame := room.frame
  have args := room.args
  have apart := room.apart
  have apart' := room.apart'
  have still := now.world.still
  have skirts := now.skirts
  rw [contextStatesCost] at now
  go_run
  go_stock leads_headerContext (P := P) (fast := fast) (skip := false) (h := b.header) (h' := h')
    (l := l) (good := good) (last := last) (w₁ := w₁) (w₂ := w₂) (t := t) (o := o) (f := f)
    libs.witness.rt libs.big libs.math libs.witness.sort libs.hashes jumps work header context
    points time_ libs.witness.types libs.logs libs.tables libs.globals logger
    with q heap ⟨e, verdict, result⟩
  · exact box.msg.header
  have type := result.type
  cases e with
  | some code =>
    rw [ite_eq_right (by cases ·)] at type
    go_run
    exact room.leave now (by region) (by tx_fact) (by tx_fact) (by tx_fact)
      ⟨.header code verdict (by tx_fact), stock.answers⟩
  | none =>
    rw [ite_eq_left rfl] at type
    go_run
    rw [slot]
    have fine : ruleCode P fast (.onTop (h' :: l) b.header) = none := by
      generalize eq : (none : Option Nat) = e at verdict
      cases verdict with
      | rule c bad => cases eq
      | skip fine no => exact fine
      | mismatch => cases eq
      | fork c fine => exact fine.trans eq
    cases fast with
    | true =>
      rw [ite_eq_right (by decide)]
      go_run 420
      have pay : witnessCost G c.txs + (3 * G.fee + D.cost) + 0 ≤
          3 * G.fee + 176 + D.cost + (contextRestCost G D c.txs + 0) := by
        rw [contextRestCost]
        omega
      refine (leads_contextWitness (e := 0) (old := ds) (more := []) libs state' room box ctxs
        (by rwa [ctxs] at at_bs) size txs base null net unsigned
        (BlockContextState.cheaper
          (e := 3 * G.fee + 176 + D.cost + (contextRestCost G D c.txs + 0)) ?_ pay) ?_).mono
        fun s back => back.imp fun q heap ⟨verdict', caches, answers⟩ => ?_
      · context_state
      · tx_fact
      by_cases ok : WitnessPart b (l.length + 1) segwit
      · exact ⟨.pass verdict ok (caches ok) (verdict'.1 ok), answers⟩
      · exact ⟨.fail verdict ok (verdict'.2 ok), answers⟩
    | false =>
      rw [ite_eq_left (by decide)]
      have rules := (ruleCode_eq_none_iff.mp fine).2
      have new : P.version.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion := fun at_ =>
        not_lt.mp fun old => (P.version.versionRule_holds_iff _).mp rules (.inl ⟨old, at_⟩)
      refine (leads_contextTime (old := ds) (e := 0) (p := P.pow) (v := P.version) (more := [])
        libs state state' room box ctxs (by rwa [ctxs] at at_bs) size txs base null net unsigned
        versions new chain.1
        (by context_state)).mono fun s back => back.imp fun q heap ⟨verdict', caches, answers⟩ => ?_
      by_cases ok : BodyContext b (l.length + 1)
          (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
          P.version.bip34Height segwit
      · exact ⟨.pass verdict ok (caches ok) (verdict'.1 ok), answers⟩
      · exact ⟨.fail verdict ok (verdict'.2 ok), answers⟩

end BtcLean.Impl.ISA.RV64.Chain

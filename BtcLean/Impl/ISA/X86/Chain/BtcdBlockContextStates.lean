import BtcLean.Impl.ISA.X86.Chain.BlockContextOutcome
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextBody
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextEntry

/-!
  # btcd's checkBlockContext on x86-64 with the states of the soft forks

  The function gets a block, the last block of the chain and flags. It checks the header,
  the lock times, the height in the coinbase, the witness commitment and the weight. It asks
  `deploymentState` about two deployments. This changes the maps with the known states.
  `DeploymentStates.on` gives the premises about them.

  Checked claims:
  * `leads_contextStates`: the function returns an answer that `BlockContextOutcome` allows. The
    rules behind the header are `BodyContext`, and `bodyContext_iff` connects them with the
    consensus model. The maps are still right.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able Answers Caches DeploymentView Fresh Given NetworkAt NewCaches VersionsAt boxCells flagWord)
open BtcLean.Impl.ISA.RV64.Chain (ContextVerdict ruleCode ruleCode_eq_none_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs ds : List (Word × Nat)} {D : DeploymentView} {csv segwit : Nat} {b : BtcLean.Block}
  {w₁ w₂ t o j : Word}
  {P : HeaderChainParams} {fast : Bool} {h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {f : Flags} {fs : Word}

/-- This pays for the check of a block with these transactions. -/
def contextStatesCost (G : Program) (D : DeploymentView) (txs : List Tx) : Nat :=
  50 * G.fee + 1264 + (3 * G.fee + 176 + D.cost + (contextRestCost G D txs + 0))

/-- The code tests bit 0 of the flags with BT. -/
private theorem flag_bit (x : Word) :
    (BitVec.setWidth 32 x).getLsbD 0 = true ↔ x &&& 1#64 = 1#64 := by
  rw [show 1#64 = BitVec.twoPow 64 0 from rfl, BitVec.and_twoPow, BitVec.getLsbD_setWidth]
  cases x.getLsbD 0 <;> decide

set_option maxRecDepth 65536 in
/-- checkBlockContext gets the chain, a block, the last block of the chain and the flags. The
first transaction is a coinbase. Bit 0 of the flags skips most of the rules. No input lies at
the address zero. -/
theorem leads_contextStates (libs : BlockContextLibs G S) (code : BlockContextCode G m)
    (logger : Logger G S 0xfc67d0#64 t o j)
    (state : DeploymentOn G S D (r 0) (r 1) 2#64 (csv ≤ l.length + 1))
    (state' : DeploymentOn G S D (r 0) (r 1) 3#64 (segwit ≤ l.length + 1))
    (ready : Ready G S r m ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs)
      (hs ++ ds) (max D.deep (G.deep + 832) + 216) (contextStatesCost G D b.txs.val))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (box : BlockBoxAt G S (r 3) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val)
    (holds : D.holds m ds) (able : ∀ s ∈ ds, Able G.base S s) (far : ∀ s ∈ ds, Away s hs)
    (slot : ∀ s ∈ ds, Apart s (r 4, 8)) {tx : Tx}
    {rest : List Tx} (txs : b.txs.val = tx :: rest) (base : tx.Coinbase) (null : ¬S.I 0#64)
    (chain : CtxAt G S nodeTable (r 1) (h' :: l)) (flags : r 7 &&& 1#64 = flagWord fast)
    (net : NetworkAt G.base S (r 0) P.pow) (unsigned : Unsigned G S (r 0))
    (versions : VersionsAt S (readLE S.start (r 0 + 48#64) 8) P.version)
    (checks : Checkpoints G S (r 0) w₁ w₂ good last) (word : readLE m (r 0 + 240#64) 8 = w₁)
    (word' : readLE m (r 0 + 248#64) 8 = w₂) (some : 0 < P.pow.powLimit)
    (bounds : P.pow.RetargetArithmeticBounded)
    (valid : ∀ x ∈ h' :: l, (P.pow.deriveTarget x.bits).isSome)
    (fixed : P.pow.noRetargeting = true → ∀ x ∈ h' :: l, x.bits = P.pow.powLimitCompact) :
    Leads G.p G.lib ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockContextBase, r, f, m, fs⟩
        ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs ++ ds)
          (contextStatesCost G D b.txs.val)
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G.base m hs bs b.txs.val new heap) (q 0) ∧
              Answers D G.base m ds heap) := by
  refine leads_contextEntry code ready args box caches holds state.same able far slot
    fun room q g heap st same same' flagAt regs => ?_
  rw [← same] at word
  rw [← same'] at word'
  clear same same' ready caches code args holds able far slot
  obtain ⟨at0, at3, at1, at7, at6, at8, at9⟩ := regs
  have blocks := chain
  context_open room st
  dsimp only at *
  have paid : contextStatesCost G D b.txs.val = 50 * G.fee + 1264 + (3 * G.fee + 176 + D.cost +
      (contextRestCost G D b.txs.val + 0)) := rfl
  xgo_run
  xgo_stock leads_headerContext (P := P) (fast := fast) (skip := false) (h := b.header) (h' := h')
    (l := l) (good := good) (last := last) (w₁ := w₁) (w₂ := w₂) (t := t) (o := o) (j := j)
    libs.witness.rt libs.big libs.math libs.witness.sort libs.hashes work header context
    points time_ libs.witness.types libs.logs libs.tables libs.globals logger
    with q heap ⟨e, verdict, result⟩
  · exact box.msg.header
  have type := result.type
  cases e with
  | some code =>
    rw [ite_eq_right (by cases ·)] at type
    xgo_run
    xgo_return
    exact ⟨.header code verdict (by xtx_fact), Stock.answers (by xcontext_stock)⟩
  | none =>
    rw [ite_eq_left rfl] at type
    xgo_run
    have fine : ruleCode P fast (.onTop (h' :: l) b.header) = none := by
      generalize eq : (none : Option Nat) = e at verdict
      cases verdict with
      | rule c bad => cases eq
      | skip fine no => exact fine
      | mismatch => cases eq
      | fork c fine => exact fine.trans eq
    have bit := (flag_bit (r 7)).trans (by rw [flags])
    cases fast with
    | true =>
      rw [ite_eq_right (by rw [bit.mpr rfl]; decide)]
      xgo_run 619
      have pay : witnessCost G b.txs.val + (3 * G.fee + D.cost) + 0 ≤
          3 * G.fee + 176 + D.cost + (contextRestCost G D b.txs.val + 0) := by
        rw [contextRestCost]
        omega
      refine Leads.mono (leads_contextWitness (f := f) (e := 0) (old := ds) (more := []) libs state'
        room box rfl at_bs size txs base null net unsigned
        (BlockContextState.cheaper
          (e := 3 * G.fee + 176 + D.cost + (contextRestCost G D b.txs.val + 0)) ?_ pay) ?_)
        fun s back => ?_
      · refine ⟨?_, stock, ⟨work, header, context, points, time_, code, witness, merkle, sizes⟩,
          ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [contextCall, SanityCall.A]
        · go_state
        · xgo_midway
        all_goals xtx_fact
      · xtx_fact
      refine back.imp fun q heap out => ?_
      obtain ⟨verdict', caches, answers⟩ := out
      by_cases ok : WitnessPart b (l.length + 1) segwit
      · exact ⟨.pass verdict ok (caches ok) (verdict'.1 ok), answers⟩
      · exact ⟨.fail verdict ok (verdict'.2 ok), answers⟩
    | false =>
      rw [ite_eq_left (Bool.eq_false_iff.mpr (bit.not.mpr (by decide)))]
      have rules := (ruleCode_eq_none_iff.mp fine).2
      have new : P.version.bip34Height ≤ l.length + 1 → 2 ≤ b.header.signedVersion := fun at_ =>
        not_lt.mp fun old => (P.version.versionRule_holds_iff _).mp rules (.inl ⟨old, at_⟩)
      refine Leads.mono (leads_contextTime (f := f) (e := 0) (p := P.pow) (v := P.version)
        (more := []) (D := D) (old := ds) libs state state' room box rfl at_bs size txs base
        null net unsigned versions new
        blocks.1 ?_) fun s back => ?_
      · refine ⟨?_, stock, ⟨work, header, context, points, time_, code, witness, merkle, sizes⟩,
          ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [contextCall, SanityCall.A]
        · go_state
        · xgo_midway
        all_goals xtx_fact
      refine back.imp fun q heap out => ?_
      obtain ⟨verdict', caches, answers⟩ := out
      by_cases ok : BodyContext b (l.length + 1)
          (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
          P.version.bip34Height segwit
      · exact ⟨.pass verdict ok (caches ok) (verdict'.1 ok), answers⟩
      · exact ⟨.fail verdict ok (verdict'.2 ok), answers⟩

end BtcLean.Impl.ISA.X86.Chain

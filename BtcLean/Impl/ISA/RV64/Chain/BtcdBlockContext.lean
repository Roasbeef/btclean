import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextStates

/-!
  # btcd's checkBlockContext on RV64, given the states of the soft forks

  This is the theorem for a program whose `deploymentState` changes nothing in the memory, see
  `Deployment`. The function of btcd keeps the states in maps. `leads_contextStates` is the
  theorem about it.

  Checked claims:
  * `leads_blockContext`: the function returns an answer that `BlockContextOutcome` allows. The
    rules behind the header are `ContextRules`: `BodyContext` without the flag, and
    `bodyContext_iff` connects it with the consensus model.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {csv segwit : Nat} {b : BtcLean.Block} {w₁ w₂ t o f : Word}
  {P : HeaderChainParams} {fast : Bool} {h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- This pays for the last parts of the function. -/
def contextBodyCost (G : Program) (txs : List Tx) : Nat :=
  11 * G.fee + 34 + (witnessCost G txs + 4 * G.fee)

/-- This pays for the check of a block with these transactions. -/
def contextCost (G : Program) (txs : List Tx) : Nat :=
  50 * G.fee + 1264 + (4 * G.fee + 176 + (contextBodyCost G txs + 0))

/-- checkBlockContext gets the chain, a block, the last block of the chain and the flags. The
first transaction is a coinbase. Bit 0 of the flags skips the rules about lock times and the
coinbase. No input lies at the address zero. The network has no signet challenge. -/
theorem leads_blockContext (libs : BlockContextLibs G S) (code : BlockContextCode G m)
    (logger : Logger G S 0xa87720#64 t o f)
    (state : Deployment G S (r 10) (r 12) 2#64 (csv ≤ l.length + 1))
    (state' : Deployment G S (r 10) (r 12) 3#64 (segwit ≤ l.length + 1))
    (ready : Ready G S r m ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs) hs
      (G.deep + 808 + 208) (contextCost G b.txs.val))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (box : BlockBoxAt G S (r 11) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G m hs) bs b.txs.val) {tx : Tx}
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
        ([(r 2 + 8#64, 32), (r 10 + 240#64, 16)] ++ boxCells bs) (contextCost G b.txs.val)
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G m hs bs b.txs.val new heap) (q 10)) := by
  have total : contextCost G b.txs.val = contextStatesCost G (noAnswers G) b.txs.val := by
    rw [contextCost, contextBodyCost, contextStatesCost, contextRestCost]
    change _ = 50 * G.fee + 1264 + (3 * G.fee + 176 + G.fee + (11 * G.fee + 34 +
      (witnessCost G b.txs.val + (3 * G.fee + G.fee)) + 0))
    omega
  have depth : G.deep + 808 + 208 = max (noAnswers G).deep (G.deep + 808) + 208 :=
    congrArg (· + 208) (max_eq_right (Nat.le_add_right G.deep 808)).symm
  rw [total] at ready ⊢
  rw [depth, ← List.append_nil hs] at ready
  have call := leads_contextStates libs code logger state.on state'.on ready args box at_bs size
    caches rfl (fun _ mem => (nomatch mem)) (fun _ mem => (nomatch mem)) txs base null chain flags
    net unsigned versions checks word word' some bounds valid fixed
  rw [List.append_nil] at call
  exact call.mono fun s back => back.imp fun _ _ out => out.1

end BtcLean.Impl.ISA.RV64.Chain

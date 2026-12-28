import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextStates

/-!
  # btcd's checkBlockContext on x86-64, given the states of the soft forks

  This is the theorem for a program whose `deploymentState` changes nothing in the memory, see
  `Deployment`. The function of btcd keeps the states in maps. `leads_contextStates` is the
  theorem about it.

  Checked claims:
  * `leads_blockContext`: the function returns an answer that `BlockContextOutcome` allows. The
    rules behind the header are `BodyContext`, and `bodyContext_iff` connects them with the
    consensus model.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Caches Given NetworkAt NewCaches VersionsAt boxCells flagWord)
open BtcLean.Impl.ISA.RV64.Chain (ContextVerdict)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus BtcLean.Consensus.Pow
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {bs : List Word}
  {hs : List (Word × Nat)} {csv segwit : Nat} {b : BtcLean.Block} {w₁ w₂ t o j : Word}
  {P : HeaderChainParams} {fast : Bool} {h' : BlockHeader} {l : List BlockHeader}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {f : Flags} {fs : Word}

/-- This pays for the last parts of the function. -/
def contextBodyCost (G : Program) (txs : List Tx) : Nat :=
  11 * G.fee + 34 + (witnessCost G txs + 4 * G.fee)

/-- This pays for the check of a block with these transactions. -/
def contextCost (G : Program) (txs : List Tx) : Nat :=
  50 * G.fee + 1264 + (4 * G.fee + 176 + (contextBodyCost G txs + 0))

/-- checkBlockContext gets the chain, a block, the last block of the chain and the flags. The
first transaction is a coinbase. Bit 0 of the flags skips most of the rules. No input lies at
the address zero. -/
theorem leads_blockContext (libs : BlockContextLibs G S) (code : BlockContextCode G m)
    (logger : Logger G S 0xfc67d0#64 t o j)
    (state : Deployment G S (r 0) (r 1) 2#64 (csv ≤ l.length + 1))
    (state' : Deployment G S (r 0) (r 1) 3#64 (segwit ≤ l.length + 1))
    (ready : Ready G S r m ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs) hs
      (G.deep + 832 + 216) (contextCost G b.txs.val))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (box : BlockBoxAt G S (r 3) b)
    (at_bs : ∀ i < b.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (size : b.size < 2 ^ 31) (caches : List.Forall₂ (Caches G.base m hs) bs b.txs.val) {tx : Tx}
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
        ([(r 4 + 8#64, 32), (r 0 + 240#64, 16)] ++ boxCells bs) (contextCost G b.txs.val)
          fun q heap => BlockContextOutcome
            (ContextVerdict P fast false (.onTop (h' :: l) b.header)
              (good (l.length + 1) b.header.hash) last)
            (ContextRules fast b (l.length + 1)
              (if csv ≤ l.length + 1 then medianTimePast (h' :: l) else b.header.time.toNat)
              P.version.bip34Height segwit)
            (∃ new, NewCaches G.base m hs bs b.txs.val new heap) (q 0)) := by
  have total : contextCost G b.txs.val = contextStatesCost G (noAnswers G) b.txs.val := by
    rw [contextCost, contextBodyCost, contextStatesCost, contextRestCost]
    change _ = 50 * G.fee + 1264 + (3 * G.fee + 176 + G.fee + (11 * G.fee + 34 +
      (witnessCost G b.txs.val + (3 * G.fee + G.fee)) + 0))
    omega
  have depth : G.deep + 832 + 216 = max (noAnswers G).deep (G.deep + 832) + 216 :=
    congrArg (· + 216) (max_eq_right (Nat.le_add_right G.deep 832)).symm
  rw [total] at ready ⊢
  rw [depth, ← List.append_nil hs] at ready
  have call := leads_contextStates (f := f) (fs := fs) libs code logger state.on state'.on ready
    args box at_bs size caches rfl (fun _ mem => (nomatch mem)) (fun _ mem => (nomatch mem))
    (fun _ mem => (nomatch mem)) txs base null chain flags net unsigned versions checks word
      word' some
    bounds valid fixed
  rw [List.append_nil] at call
  exact call.mono fun s back => { back with out := back.out.1 }

end BtcLean.Impl.ISA.X86.Chain

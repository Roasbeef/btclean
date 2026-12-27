import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanRest
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndBest
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndTotal
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndUndo
import BtcLean.Impl.ISA.RV64.Chain.Connect.EndVerify
import BtcLean.Impl.ISA.RV64.Chain.Connect.Outcomes

/-!
# `ConnectBlock` from its entry to its return

The theorem follows the machine code of the whole function. Either the block passes the rules that
the function checks, and then it connects the block, or only checks it, or fails to write its undo
data. Or the function reaches the place of a rejection for a rule that does not hold.

`total` is the room of the heap for the whole call. The part `left` pays for the loop over the
transactions, and `after` is what the loop leaves for the end. The end needs the cost of two calls
of the view.

Checked claims:

* `FreshState.copied`: a state without a verdict stays one in a copy.
* `connectWhole`: a call connects the block exactly if the block passes `CheckBlock`, BIP30, the
  rules for its transactions and the limit for the coinbase amount.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext TxsPass bip30Rule blockFees
  coinbaseValueOut)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c a : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F : List (Word × Nat)} {total after : Nat} {m heap : Memory}

/-- A state without a verdict is one in a copy too. -/
theorem FreshState.copied (h : FreshState p H a m) (same : Copy m heap a a 72)
    (taken : H.Owned heap a 72) : FreshState p H a heap := by
  obtain ⟨object, -, mode, reason, message⟩ := h
  refine ⟨object, taken, ?_, ?_, ?_⟩
  · exact (read_copied (copy_head same (k := 4) (by decide))).trans mode
  · exact (read_copied (copy_slice (o := 8) (k := 8) same (by decide))).trans reason
  · exact (read_copied (copy_slice (o := 40) (k := 8) same (by decide))).trans message

/-- A call connects the block exactly if the block passes `CheckBlock`, BIP30, the rules for its
transactions and the limit for the coinbase amount. Otherwise it is at the place where it rejects
the block for the rule that does not hold. -/
theorem connectWhole {left : Nat} {fails : Prop}
    (tools : ConnectTools B K lib cell r (mainContext s b) m)
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails)
    (site : ConnectSite B K r pow s b e rest n c t F m) (weight : b.WeightWithinLimit)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : startRoom V b + left ≤ total)
    (fit : BlockFit V K s b left after) (enough : V.cost + V.cost ≤ after) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩ fun out =>
      (∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent ∧
          CheckBlock.Wanted pow b (checkAsk r) ∧
            (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) ∧
              coinbaseValueOut b ≤ blockReward s (blockFees spent b.txs.val) ∧
                (r 15 = 0#64 ∧
                    (BlockStored site total out ∨ fails ∧ BlockUnwritten site total out) ∨
                  r 15 = 1#64 ∧ BlockChecked site total out)) ∨
        BlockRejecting site lib cell total out := by
  refine (connectLoop tools site weight all few fit).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨spent, pass, wanted, holds, at_⟩ | ⟨bad, no⟩ | bad | ⟨bad, no⟩)
  · obtain ⟨at_, mid, ready, state⟩ := at_
    dsimp only at at_ ready state
    subst at_
    have under := state.under
    obtain ⟨a, used, F', o, len, run, room, -, -, -⟩ := state.holds
    have regs : EarlyRegs r u :=
      ⟨run.regs.u2, run.regs.u9, run.regs.u24, run.regs.u26, run.regs.kept⟩
    have now := run.ending (site := site)
    have slot := run.numbers.fees
    refine (endTotal tools.early regs now ready slot).bind ?_
    rintro ⟨pc, u1, m1⟩ ⟨at_, regs, ⟨u15, ready, slot⟩, F1, now⟩
    dsimp only at at_ regs u15 ready slot now
    subst at_
    refine (endSubsidy regs u15 now ready slot).bind ?_
    rintro ⟨pc, u2, m2⟩ ⟨at_, regs, ⟨u15, ready, slot⟩, F2, now⟩
    dsimp only at at_ regs u15 ready slot now
    subst at_
    refine (endReward regs u15 now ready slot under wanted.2.2).bind ?_
    rintro ⟨pc, u3, m3⟩ (⟨low, at_, regs, ⟨ready, slot⟩, F3, now⟩ | ⟨high, there⟩)
    swap
    · exact .done (.inr (.inr (.inr (.inr ⟨spent, pass, wanted, holds, high, used, o, len,
      by omega, there⟩))))
    dsimp only at at_ regs ready slot now
    subst at_
    have finish : ∀ out,
        (r 15 = 0#64 ∧ (BlockStored site total out ∨ fails ∧ BlockUnwritten site total out) ∨
          r 15 = 1#64 ∧ BlockChecked site total out) →
          (∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent ∧
            CheckBlock.Wanted pow b (checkAsk r) ∧
              (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) ∧
                coinbaseValueOut b ≤ blockReward s (blockFees spent b.txs.val) ∧
                  (r 15 = 0#64 ∧
                    (BlockStored site total out ∨ fails ∧ BlockUnwritten site total out) ∨
                    r 15 = 1#64 ∧ BlockChecked site total out)) ∨
            BlockRejecting site lib cell total out :=
      fun out done => .inl ⟨spent, pass, wanted, holds, low, done⟩
    have mark : (r 12, 72) ∈ connectStack r :: (K.ranges ++ connectOutside r n) :=
      .tail _ (List.mem_append_right _ verdict_outside)
    refine (endVerify tools.early regs now ready).bind ?_
    rintro ⟨pc, u4, m4⟩ (⟨at_, regs, ⟨only, value, ready⟩, F4, now⟩ |
      ⟨at_, regs, ⟨store_, u18, ready⟩, F4, now⟩)
    · dsimp only at at_ regs value ready now
      subst at_
      refine (endCleanup tools.early regs.cleanup now value.2).mono ?_
      rintro out ⟨back, top, kept, result, handing, -, verdict, -, caches, -⟩
      refine finish out (.inr ⟨only, F4, ⟨back, top, kept, result, caches, used, by omega,
        handing⟩, ready.state.copied verdict (handing.mine _ mark)⟩)
    dsimp only at at_ regs u18 ready now
    subst at_
    refine (endUndo store regs all (by omega) now ready u18).bind ?_
    rintro ⟨pc, u5, m5⟩ (⟨at_, regs, ⟨value, failed⟩, F5, now⟩ |
      ⟨at_, regs, here, F5, now⟩)
    · dsimp only at at_ regs value failed now
      obtain ⟨failed, can⟩ := failed
      subst at_
      refine (endCleanup tools.early regs.cleanup now value.2).mono ?_
      rintro out ⟨back, top, kept, result, handing, -, verdict, -, caches, -⟩
      refine finish out (.inl ⟨store_, .inr ⟨can, F5, ⟨back, top, kept, result, caches, _, by omega,
        handing⟩, ?_⟩⟩)
      exact (read_copied (copy_head verdict (k := 4) (by decide))).trans failed
    dsimp only at at_ regs here now
    subst at_
    refine (endStatus tools.early store regs all (by omega) now here).bind ?_
    rintro ⟨pc, u6, m6⟩ ⟨used', less, at_, regs, here, F6, now⟩
    dsimp only at at_ regs here now
    subst at_
    refine (endBest tools.early store regs now here).bind ?_
    rintro ⟨pc, u7, m7⟩ ⟨at_, regs, ⟨value, ready, raised⟩, F7, now⟩
    dsimp only at at_ regs value ready raised now
    subst at_
    refine (endCleanup tools.early regs now value.2).mono ?_
    rintro out ⟨back, top, kept, result, handing, -, verdict, marked, caches, best, -⟩
    refine finish out (.inl ⟨store_, .inl ⟨F7, ⟨back, top, kept, result, caches, used', by omega,
      handing⟩, ready.state.copied verdict (handing.mine _ mark), best _ rfl, ?_⟩⟩)
    have word : Copy m7 out.mem (r 13 + 88#64) (r 13 + 88#64) 4 := by
      have := copy_slice (o := 4) (k := 4) marked (by decide)
      rwa [BitVec.add_assoc] at this
    rw [read_copied word]
    exact raised
  · exact .done (.inr (.inr (.inr (.inl ⟨bad, no⟩))))
  · exact .done (.inr (.inl bad))
  · exact .done (.inr (.inr (.inl ⟨bad, no⟩)))

end BtcLean.Impl.ISA.RV64.Chain

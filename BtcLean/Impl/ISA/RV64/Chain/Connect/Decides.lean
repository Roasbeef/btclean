import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectAmount
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectCheck
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectCost
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectFees
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectInputs
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectLocks
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectOverwrite
import BtcLean.Impl.ISA.RV64.Chain.Connect.RejectScripts
import BtcLean.Impl.ISA.RV64.Chain.Connect.Whole

/-!
# `ConnectBlock` decides the rules of a block

This is the theorem for the whole function, from its first instruction to its return. A call
returns true exactly if the block passes the rules, and it returns false with a rejection in the
state otherwise. The one other case is a failed write of the undo data, which needs `fails` in
`StoreTools`.

The rules are those of `CheckBlock`, BIP30, the rules for the transactions and the limit for the
amount of the coinbase. The assumptions about other functions are the fields of `ConnectTools`,
`StoreTools` and `RejectTools`.

Checked claims:

* `connectBlockDecides`: each call returns, the result is true if the block passes, and it is
  false if the block does not pass.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (ChainParams ChainState ConnectContext TxsPass bip30Rule blockFees
  coinbaseValueOut)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {B : BestView V}
  {K : ScriptCaches p H} {r : Nat → Word} {cell n c : Word} {pow : Consensus.PowParams}
  {s : ChainState} {b : BtcLean.Block} {e : Word × BlockHeader} {rest : Branch} {t : FlagTree}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {total after : Nat} {v : Word} {m : Memory}

/-- The rules that `ConnectBlock` checks for the block `b` in the state `s`. The registers of the
caller say whether `CheckBlock` checks the proof of work and the merkle root. -/
def BlockConnects (pow : Consensus.PowParams) (s : ChainState) (b : BtcLean.Block)
    (r : Nat → Word) : Prop :=
  CheckBlock.Wanted pow b (checkAsk r) ∧
    (bip30Rule ChainParams.mainnet).Holds (s.headers, s.utxos, b) ∧
      ∃ spent, TxsPass (mainContext s b) s.utxos 0 0 b.txs.val spent ∧
        coinbaseValueOut b ≤ blockReward s (blockFees spent b.txs.val)

/-- A call that has used less room than `total` has used at most `total`. -/
theorem BlockReturned.more {site : ConnectSite B K r pow s b e rest n c t F m} {small : Nat}
    {out : State} (h : BlockReturned site coins small v F' out) (le : small ≤ total) :
    BlockReturned site coins total v F' out := by
  obtain ⟨back, top, kept, result, caches, spent, used, handing⟩ := h
  exact ⟨back, top, kept, result, caches, spent, used.trans le, handing⟩

/-- **`ConnectBlock` of Core 28.0 on RV64 decides the rules of a block.** A call returns. It
returns true if the block passes the rules, and then it connects the block, or only checks it. It
returns false if the block does not pass, and then the state has the rejection. -/
theorem connectBlockDecides {left : Nat} {fails : Prop}
    (tools : ConnectTools B K lib cell r (mainContext s b) m)
    (store : StoreTools B lib (readLE m (r 10 + 72#64) 8) e.1 m fails)
    (extra : RejectTools p lib H m) (text : Linked p CoreBlockRV64.image m)
    (site : ConnectSite B K r pow s b e rest n c t F m) (weight : b.WeightWithinLimit)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : startRoom V b + left + rejectRoom ≤ total)
    (fit : BlockFit V K s b left after) (enough : V.cost + V.cost ≤ after) :
    Leads p lib ⟨coreRV64ConnectBlockBase, r, m⟩ fun out =>
      BlockConnects pow s b r ∧
          (r 15 = 0#64 ∧
              (BlockStored site total out ∨ fails ∧ BlockUnwritten site total out) ∨
            r 15 = 1#64 ∧ BlockChecked site total out) ∨
        ¬BlockConnects pow s b r ∧
          ((∃ code, CheckBlock.Blamed pow b (checkAsk r) code ∧
              (code ≠ 5#64 ∧ BlockRejected site total code out ∨
                code = 5#64 ∧ BlockFatal site total code out)) ∨
            BlockRejected site total 1#64 out) := by
  have reserve : rejectRoom ≤ total := by omega
  have smaller : total - rejectRoom ≤ total := Nat.sub_le _ _
  have less : ∃ k, V.room (r 14) m (k + (total - rejectRoom)) := by
    obtain ⟨k, room⟩ := all
    exact ⟨k + rejectRoom, by
      rwa [show k + rejectRoom + (total - rejectRoom) = k + total by omega]⟩
  refine (connectWhole (total := total - rejectRoom) tools store site weight less (by omega) fit
    enough).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨spent, pass, wanted, holds, low, done⟩ | bad | ⟨early, no⟩ | ⟨run, no⟩ |
    ⟨spent, pass, wanted, holds, high, used, o, len, le, there⟩)
  · refine .done (.inl ⟨⟨wanted, holds, spent, pass, low⟩, ?_⟩)
    rcases done with ⟨only, ⟨F1, returned, stored⟩ | ⟨can, F1, returned, mode⟩⟩ |
      ⟨only, F1, returned, fresh⟩
    · exact .inl ⟨only, .inl ⟨F1, returned.more smaller, stored⟩⟩
    · exact .inl ⟨only, .inr ⟨can, F1, returned.more smaller, mode⟩⟩
    · exact .inr ⟨only, F1, returned.more smaller, fresh⟩
  · have room : CheckBlock.checkCost b + rejectRoom ≤ total := by
      unfold startRoom at few
      omega
    refine (rejectBad tools.early extra text bad all room).mono ?_
    rintro fin ⟨code, blamed, result⟩
    exact .inr ⟨fun h => blamed.not_wanted h.1, .inl ⟨code, blamed, result⟩⟩
  · obtain ⟨at_, regs, -, F1, now⟩ := early
    dsimp only at at_ regs now
    subst at_
    refine (rejectOverwrite tools.early extra text regs now all (by omega)).mono ?_
    exact fun fin result => .inr ⟨fun h => no h.2.1, .inr result⟩
  · have failed : ¬BlockConnects pow s b r := fun ⟨_, _, spent, pass, _⟩ => no ⟨spent, pass⟩
    refine Leads.mono ?_ fun fin result => .inr ⟨failed, .inr result⟩
    obtain ⟨mid, ready, fault, at_, a, i, cost, fees, coins, spent, F1, o, len, le, state,
      finds⟩ := run
    dsimp only at at_ ready state finds
    subst at_
    have now := state.ending (site := site)
    have regs : CleanupRegs r u := ⟨state.regs.u2, state.regs.kept⟩
    have room : spent + rejectRoom ≤ total := by omega
    cases fault <;> dsimp only [RunFault.offset, RunFault.Finds] at finds ⊢
    · obtain ⟨⟨m₁, F₁, refused, sep, used⟩, u22, u23, hashShown⟩ := finds
      exact rejectInputs tools.early extra text regs rfl hashShown u22 u23 now ready
        refused sep used all room
    · obtain ⟨empty, u16⟩ := finds
      exact rejectFees tools.early extra text regs u16 empty now ready all room
    · exact rejectLocks tools.early extra text regs finds now ready all room
    · exact rejectCost tools.early extra text regs now ready all room
    · obtain ⟨⟨m₁, F₁, refused, sep, used⟩, hashShown, none1, none2⟩ := finds
      exact rejectScripts tools.early extra text regs rfl hashShown now ready refused
        sep used none1 none2 all room
  · have failed : ¬BlockConnects pow s b r := fun ⟨_, _, other, again, low⟩ => by
      have same : spent = other := Option.some.inj (pass.1.symm.trans again.1)
      subst same
      omega
    obtain ⟨at_, regs, ⟨u15, ready, -⟩, F1, now⟩ := there
    dsimp only at at_ regs u15 ready now
    subst at_
    refine (rejectAmount tools.early extra text regs u15 now ready wanted.2.2 all (by omega)).mono
      ?_
    exact fun fin result => .inr ⟨failed, .inr result⟩

end BtcLean.Impl.ISA.RV64.Chain

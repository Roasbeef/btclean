import BtcLean.Impl.ISA.RV64.Chain.BtcdSpentCopy

/-!
  # Marking a spent coin of btcd on RV64

  Checked claims:
  * `leads_spendMark`: `connectTransaction` marks an entry as spent and modified.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m heap : Memory} {a : Word} {e : CoinEntry}

/-- The entry has the bit for spent coins. -/
theorem flag_spent (e : CoinEntry) :
    (BitVec.ofNat 64 (flagByte e) &&& 2#64 = 0#64) ↔ e.spent = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

/-- The flags of the entry behind the write. -/
theorem flag_marked (h : e.spent = false) :
    BitVec.setWidth 64 (BitVec.setWidth 8 ((BitVec.ofNat 64 (flagByte e) ||| 6#64) >>> 0)) =
      BitVec.ofNat 64 (flagByte e.spend) := by
  obtain ⟨⟨_, _, first⟩, _, modified, fresh⟩ := e
  subst h
  cases first <;> cases modified <;> cases fresh <;> simp [flagByte, CoinEntry.spend]

/-- Spending keeps the coin. -/
theorem CoinEntry.spend_coin (e : CoinEntry) : e.spend.coin = e.coin := by
  unfold CoinEntry.spend
  split <;> rfl

set_option maxRecDepth 65536 in
/-- The entry is at X5. -/
theorem leads_spendMark (code : Linked G.p BtcdCoinsRV64.image m) (entry : CoinEntryAt G S m a e)
    (at5 : r 5 = a) :
    Leads G.p G.lib ⟨0x2f7eec#64, r, m⟩ fun t => t.pc = 0x2f7db2#64 ∧
      (t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6) ∧ Changes [(a, 40)] m t.mem ∧
      CoinEntryAt G S t.mem a e.spend := by
  have cells := entry.cells
  have flags := entry.flags
  go_run
  refine leads_branch (fun new => ?_) fun old => ?_
  · have fresh := (flag_spent e).mp new
    go_run 0xc2
    have coin := CoinEntry.spend_coin e
    refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩,
      ?_, entry.some, cells, ?_, ?_, ?_, ?_, ?_, coin ▸ entry.low, ?_⟩
    · dsimp only
      region
    all_goals simp only [readMemory]
    · rw [coin]; exact entry.amount
    · rw [coin]; exact entry.script
    · rw [coin]; exact entry.len
    · rw [coin]; exact entry.room
    · rw [coin]; exact entry.height
    · exact flag_marked fresh
  · have gone : e.spent = true := by
      rwa [flag_spent, Bool.not_eq_false] at old
    have same : e.spend = e := ite_eq_left gone
    rw [same]
    exact .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut]⟩,
      fun _ _ => rfl, entry⟩

end BtcLean.Impl.ISA.RV64.Chain

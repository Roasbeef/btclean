import BtcLean.Impl.ISA.RV64.Chain.BtcdSpendMark
import BtcLean.Impl.ISA.X86.Chain.BtcdSpentCopy

/-!
  # Marking a spent coin of btcd on x86-64

  Checked claims:
  * `leads_spendMark`: `connectTransaction` marks an entry as spent and modified.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinEntryAt Given flagByte)
open BtcLean.Impl.ISA.RV64.Chain (CoinEntry.spend_coin)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r u : Nat → Word} {m start : Memory} {a : Word}
  {e : CoinEntry} {g : Flags} {fs : Word} {cost D : Nat}

/-- The test for the bit for spent coins. -/
theorem flag_spent (e : CoinEntry) :
    (BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)) &&& 2#8 = 0#8) ↔ e.spent = false := by
  unfold flagByte
  cases e.coin.provenance.coinbase <;> cases e.spent <;> cases e.modified <;> cases e.fresh <;>
    decide

/-- The flags of the entry behind the write. -/
theorem flag_marked (h : e.spent = false) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 (flagByte e)))
        ||| 6#32))) >>> 0)) =
      BitVec.ofNat 64 (flagByte e.spend) := by
  obtain ⟨⟨_, _, first⟩, _, modified, fresh⟩ := e
  subst h
  cases first <;> cases modified <;> cases fresh <;> simp [flagByte, CoinEntry.spend]

set_option maxRecDepth 65536 in
/-- The entry is at RDX. -/
theorem leads_spendMark (code : Linked G.p BtcdCoinsAMD64.image m)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 0, 8)] (G.deep + D) cost) (big : 184 ≤ D)
    (mid : Midway G 176 u start r m) (entry : CoinEntryAt G.base S m a e)
    (apart : Away (a, 40) [(u 4 + 18446744073709551432#64, 184), (u 4 + 8#64, 32), (u 4, 8),
      (u 0, 8)]) (at2 : r 2 = a) :
    Leads G.p G.lib ⟨0x7bfe4a#64, r, g, m, fs⟩ fun t => t.pc = 0x7bfcb4#64 ∧ t.fsBase = fs ∧
      Midway G 176 u start t.regs t.mem ∧ t.regs 8 = r 8 ∧ Changes [(a, 40)] m t.mem ∧
      CoinEntryAt G.base S t.mem a e.spend := by
  have cells : Owned (reads G.p) (writes G.p) 8 _ := entry.cells
  have flags := entry.flags
  obtain ⟨top, base, thread, low, high, forward, back, saved⟩ := mid
  xgo_run
  refine leads_branch (fun new => ?_) fun old => ?_
  · have fresh := (flag_spent e).mp new
    xgo_run 212
    have coin := CoinEntry.spend_coin e
    have clear := apart
    refine .done ⟨rfl, rfl, ⟨top, base, thread, low, high, forward, ?_, ?_⟩, rfl, ?_, entry.some,
      entry.cells, ?_, ?_, ?_, ?_, ?_, coin ▸ entry.low, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory]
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
    exact .done ⟨rfl, rfl, ⟨top, base, thread, low, high, forward, back, saved⟩, rfl,
      fun _ _ => rfl, entry⟩

end BtcLean.Impl.ISA.X86.Chain

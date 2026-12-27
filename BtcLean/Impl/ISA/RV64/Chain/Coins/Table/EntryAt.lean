import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Entry
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpentAt

/-!
# An entry of a coin cache in memory

A node has 120 bytes. The first word leads to the next node. The outpoint follows at 8, two
pointers of the list of changed entries at 48 and 56, the flags at 64 and the coin at 72.

Checked claims:

* `CacheEntryAt.through`: an entry survives a step that leaves its bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {e : Entry} {F T : List (Word × Nat)}
  {R : Memory → Nat → Prop} {k : Nat} {m heap : Memory}

/-- The coin object of an entry. A lent object can have any bytes. -/
def EntryCoin (p : Permissions) (H : Heap (Data p)) (e : Entry) (m : Memory) : Prop :=
  match e.coin with
  | none => e.lent = true ∨ SpentAt (e.node + 72#64) m
  | some coin => TempCoin p H (e.node + 72#64) coin e.place m

/-- The entry in memory. The pointers of the lists are not a part of this claim. -/
structure CacheEntryAt (p : Permissions) (H : Heap (Data p)) (e : Entry) (m : Memory) : Prop where
  /-- The program may use the node. -/
  own : Owned p.readable p.writable 8 (e.node, 120)
  /-- The node is in use. -/
  taken : H.Owned m e.node 120
  /-- The outpoint. -/
  key : OutPointAt p (e.node + 8#64) e.key m
  /-- The flags. -/
  flags : readLE m (e.node + 64#64) 1 = e.flags
  /-- The coin. -/
  coin : EntryCoin p H e m

/-- The entry survives a step that is apart from its bytes. -/
theorem CacheEntryAt.through (h : CacheEntryAt p H e m) (step : Through H R F T k m heap)
    (stay : H.Owned heap e.node 120) (off : ∀ b ∈ e.body, ∀ q ∈ F ++ T, Apart q b) :
    CacheEntryAt p H e heap := by
  obtain ⟨own, taken, key, flags, coin⟩ := h
  have low := step.copy (taken_part taken (show Part (e.node + 8#64, 40) (e.node, 120) by region))
    (off _ (.head _))
  have high := step.copy
    (taken_part taken (show Part (e.node + 64#64, 56) (e.node, 120) by region))
    (off _ (.tail _ (.head _)))
  refine ⟨own, stay, key.copied (copy_head low (by omega)), ?_, ?_⟩
  · rw [← flags]
    exact read_copied (copy_head high (by omega))
  · unfold EntryCoin at coin ⊢
    split at coin
    · refine coin.imp id fun ⟨value, size⟩ => ⟨?_, ?_⟩
      · rv_fact
      · rv_fact
    · rename_i c some
      refine coin.through step (fun q mem => (off _ (.tail _ (.head _)) q mem).mono_right ?_)
        fun b mem => off b (.tail _ (.tail _ ?_))
      · region
      · rw [Entry.blocks, some]
        exact mem

end BtcLean.Impl.ISA.RV64.Chain

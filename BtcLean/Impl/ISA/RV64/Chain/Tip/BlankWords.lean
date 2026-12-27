import BtcLean.Impl.ISA.RV64.Chain.Tip.BlankBlock
import BtcLean.Impl.ISA.RV64.Chain.Tip.RangesKept

/-!
  # The words of a new block

  `ConnectTip` and `DisconnectTip` write a block without transactions into new memory before they
  read a block from a file.

  Checked claims:
  * `blank_block`: the first words and the vector of transactions make a block without transactions.
  * `BlankFront.copied`, `BlankBack.copied`: these words survive a step that keeps them.
  * `blank_live`: the memory stays a block of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {s : Word} {mid heap : Memory}

/-- The memory of the block stays a block of the allocator when the program writes into it. -/
theorem blank_live (live : H.block mid s 168) (nonzero : s ≠ 0#64)
    (own : H.Owned mid s 168) (step : Changes [(s, 168)] mid heap) : H.block heap s 168 :=
  (Since.changes step (List.forall_mem_singleton.mpr own)).blocks _ _ (Nat.succ_pos _) nonzero live
    fun _ mem => nomatch mem

/-- The first seven words of the new memory. -/
def BlankFront (s : Word) (m : Memory) : Prop :=
  readLE m s 8 = 13505664#64 ∧ readLE m (s + 8#64) 8 = 0#64 ∧ readLE m (s + 16#64) 8 = 0#64 ∧
    readLE m (s + 24#64) 8 = 0#64 ∧ readLE m (s + 32#64) 8 = 0#64 ∧
      readLE m (s + 40#64) 8 = 0#64 ∧ readLE m (s + 48#64) 8 = 4294967297#64

/-- They survive a step that keeps them. -/
theorem BlankFront.copied (h : BlankFront s mid) (copy : Copy mid heap s s 60) :
    BlankFront s heap := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The two hashes and the word after them are at different addresses. -/
theorem hashes_apart (s : Word) : s + 60#64 ≠ s + 92#64 ∧ s + 92#64 ≠ s + 124#64 := by
  constructor <;> intro h <;> bv_decide

/-- The three words of the vector of transactions. -/
def BlankBack (s : Word) (m : Memory) : Prop :=
  readLE m (s + 136#64) 8 = 0#64 ∧ readLE m (s + 144#64) 8 = 0#64 ∧
    readLE m (s + 152#64) 8 = 0#64

/-- They survive a step that keeps them. -/
theorem BlankBack.copied (h : BlankBack s mid)
    (copy : Copy mid heap (s + 124#64) (s + 124#64) 44) : BlankBack s heap := by
  obtain ⟨w0, w1, w2⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact⟩

/-- The block without transactions. -/
theorem blank_block (block : Owned p.readable p.writable 16 (s, 168))
    (front : BlankFront s heap) (back : BlankBack s heap) : BlankBlock p s heap := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := front
  obtain ⟨b0, b1, b2⟩ := back
  exact ⟨by region, w0, fun j lt => match j, lt with
    | 0, _ => w1
    | 1, _ => w2
    | 2, _ => w3
    | 3, _ => w4
    | 4, _ => w5, w6, fun j lt => match j, lt with
    | 0, _ => b0
    | 1, _ => b1
    | 2, _ => b2⟩

end BtcLean.Impl.ISA.RV64.Chain

import BtcLean.Impl.ISA.RV64.Chain.Model.RunsFirstSanity
import BtcLean.Impl.ISA.X86.Chain.BtcdFirstSanity
import BtcLean.Impl.ISA.X86.Chain.Model.RunsBlockSanity

/-!
  # The assumptions about btcd's checkBlockSanity for a new block can hold on x86-64

  Checked claims:
  * `holds_newBlock`: a memory has a block from the network. It has stored bytes and no list
    of transactions.
  * `runs_firstSanity`: checkBlockSanity returns its verdict in a program that meets all
    assumptions at once, for each such block of moderate size, each limit below 2^256, each
    time and all flags.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds bare boxedInput boxedInput_length linksAt msgAt newAt
  newAt_even newBytes newBytes_length rawsAt restAt restAt_even scriptCount storedAt)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The bytes are a block from the network. -/
theorem holds_newBlock {S : Given} {e : Nat} {b : BtcLean.Block}
    (h : Holds S e (newBytes e b)) (near : Near S) (even : e % 8 = 0) (pos : 0 < e)
    (low : newAt e b + 104 ≤ 0x10000000)
    (cells : Owned (reads simple.p) (writes simple.p) 8 (BitVec.ofNat 64 (newAt e b + 72), 32))
    (zero : ∀ x, Hits (BitVec.ofNat 64 (newAt e b + 72), 32) x → S.start x = 0) :
    NewBlockAt simple S S.start (BitVec.ofNat 64 (newAt e b)) b ∧
      readLE S.start (BitVec.ofNat 64 (newAt e b) + 16#64) 8 ≠ 0#64 := by
  obtain ⟨old, filled⟩ := h.newBlock even pos low
    ⟨⟨cells.aligned, cells.read.1, fun _ _ => trivial⟩, cells.write.1,
      fun i lt => (cells.write.2 i lt).2⟩ zero
  have place : BitVec.ofNat 64 (newAt e b) + 72#64 = BitVec.ofNat 64 (newAt e b + 72) :=
    (BitVec.ofNat_add ..).symm
  have big : e ≤ newAt e b := by
    simp only [newAt, storedAt]
    omega
  have ptr : S.data (BitVec.ofNat 64 (newAt e b)) = BitVec.ofNat 64 e :=
    h.right.right.left.number (by decide) (by omega)
  refine ⟨⟨(low_small ?_).shown old.shown, place ▸ cells, old.off, old.own, ?_,
    old.raw.imp id fun ⟨cap, raw⟩ => ⟨cap, { raw with text := near_text near raw.text }⟩,
    old.empty, old.flag⟩, filled⟩
  · dsimp only
    rw [BitVec.toNat_ofNat]
    omega
  · rw [ptr]
    exact holds_block h.left even near

/-- The cost of the check in the simple program. -/
theorem firstCost_le {txs : List Tx} (few : txs.length ≤ 50) (scripts : scriptCount txs ≤ 300)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) :
    firstCost simple sets txs ≤ 0x8000000 := by
  have fee : simple.fee = 0x10000 := rfl
  have := sanityCost_le few scripts size
  rw [sanityCost, fee] at this
  rw [firstCost, fee]
  omega

/-- checkBlockSanity returns in this program for a block from the network. So its theorem
says something. -/
theorem runs_firstSanity (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256) (flags : Word)
    (now : Nat) (soon : now < 2 ^ 40) (few : b.txs.val.length ≤ 50)
    (scripts : scriptCount b.txs.val ≤ 300) (size : b.size ≤ 0x100000)
    (small : (boxedInput limit (bare b) (newBytes (restAt limit (bare b)) b)).length ≤ 0xff000)
    (f : Flags) (fs : Word) :
    ∃ (G : Program) (S : Given) (r : Nat → Word) (m : Memory),
      NewBlockAt G S m (r 0) b ∧ readLE S.start (r 0 + 16#64) 8 ≠ 0#64 ∧ r 6 = flags ∧
      Leads G.p G.lib ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
        (Returned G ⟨btcdAMD64BlockSanityBase, r, f, m, fs⟩
          [(r 4 + 8#64, 40), (r 0 + 72#64, 32)] (firstCost G sets b.txs.val)
          (FirstVerdict G S m (r 0) b limit (r 6 &&& 2#64 == 0#64) (· = now))) := by
  have sum : (b.txs.val.map Tx.strippedSize).sum ≤ 0x100000 := by
    have := b.strippedSize_le_size
    rw [block_strippedSize] at this
    omega
  generalize start : restAt limit (bare b) = e at small
  have even : e % 8 = 0 := start ▸ restAt_even limit (bare b)
  have stop : e + (newBytes e b).length = 0x0f001000 +
      (boxedInput limit (bare b) (newBytes e b)).length := start ▸ boxedInput_length ..
  have pos : 0 < e := by
    rw [← start, restAt, rawsAt, msgAt, linksAt]
    omega
  obtain ⟨S, r, bs, args, call⟩ := exists_boxed (bare b) limit less (newBytes e b)
    (show 0 ≤ 0x1000 by decide) (small.trans (by decide))
    (fun k => if k = 0 then BitVec.ofNat 64 (newAt e b) else if k = 3 then 0x0f001068#64 else
      if k = 1 then 0xb00940#64 else if k = 7 then BitVec.ofNat 64 now else flags)
    (spill := 40) (depth := 592 + 584) (by decide) (by decide) (firstCost_le few scripts sum)
  have one : r 0 = BitVec.ofNat 64 (newAt e b) := args 0 (by decide)
  have two : r 3 = 0x0f001068#64 := args 3 (by decide)
  have three : r 1 = 0xb00940#64 := args 1 (by decide)
  have four : r 7 = BitVec.ofNat 64 now := args 7 (by decide)
  have five : r 6 = flags := args 6 (by decide)
  have libs := call.libs (r 7)
  have clock : (r 7).toNat % 2 ^ 40 = now := by
    rw [four, BitVec.toNat_ofNat]
    omega
  rw [clock] at libs
  obtain ⟨d, len, cap, max⟩ := call.max
  obtain rfl : bs = [] := List.length_eq_zero_iff.mp call.caches.length_eq
  have ready := call.behind 32 (by decide)
  have cells := call.words
  have zero := call.zero
  have rest := call.rest
  rw [start, newBytes_length] at ready cells zero
  rw [start] at rest
  rw [newBytes_length] at stop
  have aligned := newAt_even e b even
  have ⟨box, filled⟩ := holds_newBlock rest (fun x own => (call.low x own).trans (by decide)) even
    pos (by omega) (cells (by omega) 32 (by decide)) fun x hit =>
    zero x (Nat.lt_of_lt_of_le (m := 32) hit (show 32 ≤ 4096 by decide))
  rw [← one] at box filled
  rw [← two] at max
  rw [show BitVec.ofNat 64 (newAt e b + 72) = r 0 + 72#64 by rw [one, BitVec.ofNat_add]] at ready
  refine ⟨simple, S, r, S.start, box, filled, five, leads_firstSanity libs call.code ready call.args
    box max three rfl (by omega)⟩

end BtcLean.Impl.ISA.X86.Chain.Model

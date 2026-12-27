import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Closing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Finish
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Start
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordFive
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordFour
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordOne
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordThree
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.WordTwo

/-!
# The hash code of an outpoint in Core on RV64

`SipHashUint256Extra` is SipHash-2-4 of the 32 bytes of a hash and four more bytes. The
hash table of a coin cache uses it with the number of the output and a secret key.

Checked claims:

* `leads_outPointHash`: the function returns SipHash-2-4 of the outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {o : OutPoint}

/-- The four words of the hash of a transaction. -/
def hashWords (x : Hash256) : List Word :=
  (List.range 4).map fun i =>
    readLE (fun a => (x.bytes.getD a.toNat 0).toBitVec) (BitVec.ofNat 64 (8 * i)) 8

/-- The hash code of an outpoint for the key `k0`, `k1`. -/
def outPointHash (k0 k1 : Word) (o : OutPoint) : Word :=
  SipHash.hash k0 k1 (hashWords o.txid ++ [lastWord o])

/-- The words in memory. -/
theorem spells_words {a : Word} {x : Hash256} (h : Spells a x.bytes m) :
    hashWords x = [readLE m a 8, readLE m (a + 8#64) 8, readLE m (a + 16#64) 8,
      readLE m (a + 24#64) 8] := by
  have one (k : Nat) (le : k + 8 ≤ 32) : readLE m (a + BitVec.ofNat 64 k) 8 =
      readLE (fun a => (x.bytes.getD a.toNat 0).toBitVec) (BitVec.ofNat 64 k) 8 := by
    have size : x.bytes.length = 32 := x.length_val
    refine read_copied fun i lt => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show m (a + BitVec.ofNat 64 (k + i)) = _ from h (k + i) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have first := one 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [first, one 8 (by decide), one 16 (by decide), one 24 (by decide)]
  rfl

set_option maxRecDepth 65536 in
/-- `SipHashUint256Extra` returns the hash code of the outpoint. -/
theorem leads_outPointHash (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (table : HashStart p m) (site : HashSite p r o m) :
    Leads p lib ⟨coreRV64OutPointHashBase, r, m⟩
      (Returned ⟨coreRV64OutPointHashBase, r, m⟩ [(r 2 - 96#64, 96)] fun q _ =>
        q 10 = outPointHash (r 10) (r 11) o) := by
  refine (leads_hashStart host code table site).bind ?_
  rintro ⟨_, w, heap⟩ ⟨rfl, saved, regs⟩
  refine (leads_oneA site saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_oneB site saved regs).bind ?_
  clear saved regs
  rintro ⟨_, w, heap⟩ ⟨rfl, saved, regs⟩
  refine (leads_twoA site saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_twoB site saved regs).bind ?_
  clear saved regs
  rintro ⟨_, w, heap⟩ ⟨rfl, saved, regs⟩
  refine (leads_threeA site saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_threeB site saved regs).bind ?_
  clear saved regs
  rintro ⟨_, w, heap⟩ ⟨rfl, saved, regs⟩
  refine (leads_fourA saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_fourB site saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_fiveA saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_fiveB saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_endA saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_endB saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_endC saved regs).bind ?_
  clear regs
  rintro ⟨_, w, _⟩ ⟨rfl, rfl, regs⟩
  refine (leads_endD saved regs).bind ?_
  clear regs
  rintro ⟨_, w, mem⟩ ⟨rfl, eq, kept, top, at_, sum⟩
  dsimp only at eq
  subst eq
  dsimp only at kept top at_ sum saved
  have value : outPointHash (r 10) (r 11) o = w 10 ^^^ w 15 := by
    rw [sum, outPointHash, spells_words site.bytes]
    rfl
  rw [value]
  clear sum value
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨⟨host', code', s1, s8, s9, s18, s19, changes⟩, sg⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code' .outPointHash
  rv_run code'
  rv_run code'
  rv_return

end BtcLean.Impl.ISA.RV64.Chain

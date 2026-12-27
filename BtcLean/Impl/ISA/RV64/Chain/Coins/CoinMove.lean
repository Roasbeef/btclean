import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# A coin moves to another object

The move constructor of a coin copies the object. A script in a block of its own keeps the block.

Checked claims:

* `copy_more`: a copy with one more word.
* `code_moved`: the new object gets both bit fields of the last word.
* `TempCoin.moved`: the new object has the coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a b d : Word} {coin : Coin}
  {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {c n k : Nat} {m heap : Memory}

/-- The next `k` bytes of a copy. -/
theorem copy_more (copy : Copy m heap a b n)
    (same : readLE heap (a + BitVec.ofNat 64 n) k = readLE m (b + BitVec.ofNat 64 n) k)
    (few : k ≤ 8 := by decide) : Copy m heap a b (n + k) := fun i lt => by
  by_cases less : i < n
  · exact copy i less
  · have one := readLE_byte heap (a + BitVec.ofNat 64 n) (w := k) (i := i - n) few (by omega)
    have two := readLE_byte m (b + BitVec.ofNat 64 n) (w := k) (i := i - n) few (by omega)
    rw [same, two, word, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (Nat.not_lt.mp less)] at one
    exact one.symm

/-- The low half of a word. -/
private theorem low_half (m : Memory) (a : Word) :
    readLE m a 4 = readLE m a 8 &&& 4294967295#64 := by
  simp only [readLE]
  bv_decide

/-- The move of the height and of the coinbase bit. The program writes the two bit fields one after
the other. The word `x` was in the new object. -/
theorem code_moved (m : Memory) (a x : Word) : BitVec.setWidth 64 (BitVec.setWidth 32
    ((BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 x) &&&
      18446744073709551614#64 ||| readLE m a 8 &&& 1#64)) &&& 1#64 |||
        readLE m a 8 &&& 18446744073709551614#64) >>> 0)) = readLE m a 4 := by
  rw [low_half]
  generalize readLE m a 8 = y
  bv_decide

/-- The script of the coin at the new place `b`. -/
theorem TempScript.moved {bytes : List UInt8} (h : TempScript p H a bytes d m)
    (step : Through H R F T c m heap) (two : ∀ q ∈ scriptBlock d bytes.length, ∀ f ∈ F ++ T,
      Apart f q) (valid : ∀ q ∈ scriptBlock d bytes.length, q.1 ≠ 0#64)
    (object : Span p.readable b 32) (copy : Copy m heap b a 32) :
    ∃ d', TempScript p H b bytes d' heap ∧
      scriptBlock d' bytes.length = scriptBlock d bytes.length := by
  obtain ⟨size, place, wrap, same⟩ := h
  have last : readLE heap (b + 28#64) 4 = readLE m (a + 28#64) 4 :=
    read_copied (copy_slice copy (o := 28) (k := 4) (by omega))
  rcases place with ⟨short, rfl⟩ | ⟨long, ptr, own, live⟩
  · refine ⟨b, ⟨last.trans size, .inl ⟨short, rfl⟩, ?_, fun i lt => ?_⟩, ?_⟩
    · have := object.1
      omega
    · exact (copy i (by omega)).trans (same i lt)
    · simp [scriptBlock, short]
  · have mem : (d, bytes.length) ∈ scriptBlock d bytes.length := mem_block.mpr ⟨long, rfl⟩
    refine ⟨d, ⟨last.trans size, .inr ⟨long, (read_copied (copy_head copy (by omega))).trans ptr,
      own, ?_⟩, wrap, fun i lt => ?_⟩, rfl⟩
    · refine step.blocks _ _ (by omega) (valid _ mem) live (outside_apart (a := d)
        (n := bytes.length) (fun f inside => two _ mem f (List.mem_append_left _ inside)) ?_)
      rw [Hits, BitVec.sub_self]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) long
    · exact ((step.copy (H.inside _ _ _ live) (two _ mem)) i lt).trans (same i lt)

/-- The block of the script is in use. -/
theorem TempCoin.block_taken (h : TempCoin p H a coin d m) :
    ∀ q ∈ coinBlock d coin, H.Owned m q.1 q.2 := fun q mem => by
  obtain ⟨long, rfl⟩ := mem_block.mp mem
  rcases h.script.place with ⟨short, -⟩ | ⟨-, -, -, live⟩
  · omega
  · exact H.inside _ _ _ live

/-- The coin of the object at `a` is in the object at `b` now. -/
theorem TempCoin.moved (h : TempCoin p H a coin d m) (step : Through H R F T c m heap)
    (two : ∀ q ∈ coinBlock d coin, ∀ f ∈ F ++ T, Apart f q)
    (object : Owned p.readable p.writable 8 (b, 48)) (taken : H.Owned heap b 48)
    (copy : Copy m heap b a 40) (origin : readLE heap (b + 40#64) 4 = readLE m (a + 40#64) 4) :
    ∃ d', TempCoin p H b coin d' heap ∧ coinBlock d' coin = coinBlock d coin := by
  obtain ⟨old, -, value, unspent, script, valid, code, high⟩ := h
  obtain ⟨d', script', eq⟩ := script.moved step two valid (b := b + 8#64)
    (object.read.field 8 32 (by omega)) (copy_slice copy (o := 8) (k := 32) (by omega))
  exact ⟨d', ⟨object, taken, (read_copied (copy_head copy (by omega))).trans value, unspent,
    script', by rwa [coinBlock, eq], origin.trans code, high⟩, eq⟩

end BtcLean.Impl.ISA.RV64.Chain

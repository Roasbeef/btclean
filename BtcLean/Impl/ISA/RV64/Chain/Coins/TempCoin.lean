import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.TempScript

/-!
# Coin objects that the program writes

`AddCoins` builds a coin on its stack, and `UpdateCoins` moves the coins that a
transaction spends into the undo data. The script of such a coin is inside the object, or
it has a block of its own, which moves together with the object.

Checked claims:

* `TempCoin.through`: the coin survives a step of a view that is apart from it.
* `TempCoin.after`: the coin survives changes of other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a d : Word} {coin : Coin}
  {F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k n : Nat} {b : Word × Nat} {m heap : Memory}

/-- The block at `d` for a script of `n` bytes. A script of 28 bytes or less is inside its
object and has no block. -/
def scriptBlock (d : Word) (n : Nat) : List (Word × Nat) := if n ≤ 28 then [] else [(d, n)]

/-- The block of the script of a coin. -/
abbrev coinBlock (d : Word) (coin : Coin) : List (Word × Nat) :=
  scriptBlock d coin.output.scriptPubKey.code.val.length

/-- The only block. -/
theorem mem_block : b ∈ scriptBlock d n ↔ 28 < n ∧ b = (d, n) := by
  unfold scriptBlock
  split
  · simp only [List.not_mem_nil, false_iff]
    omega
  · simp only [List.mem_singleton]
    exact ⟨fun eq => ⟨by omega, eq⟩, fun both => both.2⟩

/-- The coin object of the program at `a`. The bytes of its script are at `d`. -/
structure TempCoin (p : Permissions) (H : Heap (Data p)) (a : Word) (coin : Coin) (d : Word)
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 48)
  /-- The object is in use. -/
  taken : H.Owned m a 48
  /-- The amount. -/
  value : readLE m a 8 = coin.output.value.toBitVec
  /-- It is not the mark of a spent coin. -/
  unspent : coin.output.value.toBitVec ≠ spentValue
  /-- The script. -/
  script : TempScript p H (a + 8#64) coin.output.scriptPubKey.code.val d m
  /-- Its block is not at the null address. -/
  valid : ∀ b ∈ coinBlock d coin, b.1 ≠ 0#64
  /-- The height and the coinbase flag. -/
  origin : readLE m (a + 40#64) 4 = BitVec.ofNat 64 (coinCode coin.provenance)
  /-- The height has 31 bits. -/
  high : coin.provenance.height < 2 ^ 31

/-- A script object survives a step of a view that is apart from it. -/
theorem TempScript.through {bytes : List UInt8} (h : TempScript p H a bytes d m)
    (taken : H.Owned m a 32) (step : Through H R F T k m heap) (one : ∀ q ∈ F ++ T, Apart q (a, 32))
    (two : ∀ b ∈ scriptBlock d bytes.length, ∀ q ∈ F ++ T, Apart q b)
    (valid : ∀ b ∈ scriptBlock d bytes.length, b.1 ≠ 0#64) : TempScript p H a bytes d heap := by
  obtain ⟨size, place, wrap, same⟩ := h
  have first := step.copy taken one
  have ptr : readLE heap a 8 = readLE m a 8 := by rv_fact
  have last : readLE heap (a + 28#64) 4 = readLE m (a + 28#64) 4 := by rv_fact
  refine ⟨last.trans size, place.imp id fun ⟨long, at_, own, live⟩ => ⟨long, ptr.trans at_, own,
    step.blocks _ _ (by omega) (valid _ (mem_block.mpr ⟨long, rfl⟩)) live
      (outside_apart (a := d) (n := bytes.length) (fun f mem =>
        two _ (mem_block.mpr ⟨long, rfl⟩) f (List.mem_append_left _ mem)) (by
          rw [Hits, BitVec.sub_self]
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) long))⟩, wrap, ?_⟩
  rcases place with ⟨short, rfl⟩ | ⟨long, -, -, live⟩
  · exact fun i lt => (first i (by omega)).trans (same i lt)
  · exact same.copied (step.copy (Heap.block_owned live) (two _ (mem_block.mpr ⟨long, rfl⟩)))

/-- A script object survives changes of other ranges. -/
theorem TempScript.after {bytes : List UInt8} (h : TempScript p H a bytes d m)
    (taken : H.Owned m a 32) (step : Since H [] T k m heap) (one : ∀ q ∈ T, Apart q (a, 32))
    (two : ∀ b ∈ scriptBlock d bytes.length, ∀ q ∈ T, Apart q b)
    (valid : ∀ b ∈ scriptBlock d bytes.length, b.1 ≠ 0#64) : TempScript p H a bytes d heap :=
  h.through (F := []) taken step.plain one two valid

/-- The coin survives a step of a view that is apart from it. -/
theorem TempCoin.through (h : TempCoin p H a coin d m) (step : Through H R F T k m heap)
    (one : ∀ q ∈ F ++ T, Apart q (a, 48)) (two : ∀ b ∈ coinBlock d coin, ∀ q ∈ F ++ T, Apart q b) :
    TempCoin p H a coin d heap := by
  obtain ⟨object, taken, value, unspent, script, valid, origin, high⟩ := h
  have copy := step.copy taken one
  have part : Part (a + 8#64, 32) (a, 48) := by region
  have first : readLE heap a 8 = readLE m a 8 := by rv_fact
  have last : readLE heap (a + 40#64) 4 = readLE m (a + 40#64) 4 := by rv_fact
  exact ⟨object, step.owned taken fun f mem => one f (List.mem_append_left _ mem),
    first.trans value, unspent, script.through (taken_part taken part) step
      (fun q mem => (one q mem).mono_right part) two valid, valid, last.trans origin, high⟩

/-- The coin survives changes of other ranges. -/
theorem TempCoin.after (h : TempCoin p H a coin d m) (step : Since H [] T k m heap)
    (one : ∀ q ∈ T, Apart q (a, 48)) (two : ∀ b ∈ coinBlock d coin, ∀ q ∈ T, Apart q b) :
    TempCoin p H a coin d heap := h.through (F := []) step.plain one two

end BtcLean.Impl.ISA.RV64.Chain

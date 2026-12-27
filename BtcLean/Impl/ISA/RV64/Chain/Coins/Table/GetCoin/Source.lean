import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# A coin object that `GetCoin` copies

`GetCoin` copies the coin object of an entry. The entry can stand for a spent coin. The copy treats
both cases in the same way: the object has an amount, a script and a code word.

Checked claims:

* `CoinSource.after`: the object survives the steps of the copy.
* `CoinSource.ofCoin`, `CoinSource.ofSpent`: the two cases.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {x d value origin : Word} {data : List UInt8}
  {T : List (Word × Nat)} {c : Nat} {m heap : Memory}

/-- The longest script that a coin set of Core has. -/
abbrev coinScriptLimit : Nat := 10000

/-- The entry at `x` has an amount, a script at `d` and a code word. They are apart from the ranges
`T`, which the copy changes. -/
structure CoinSource (p : Permissions) (H : Heap (Data p)) (T : List (Word × Nat)) (x : Word)
    (value origin : Word) (data : List UInt8) (d : Word) (m : Memory) : Prop where
  /-- The program may use the entry. -/
  own : Owned p.readable p.writable 8 (x, 120)
  /-- The entry is in use. -/
  taken : H.Owned m x 120
  /-- The amount. -/
  amount : readLE m (x + 72#64) 8 = value
  /-- The script. -/
  script : TempScript p H (x + 80#64) data d m
  /-- Its block is not at the null address. -/
  valid : ∀ b ∈ scriptBlock d data.length, b.1 ≠ 0#64
  /-- The code word. -/
  code : readLE m (x + 112#64) 4 = origin
  /-- The script is short. -/
  few : data.length ≤ coinScriptLimit
  /-- The entry is apart from the ranges. -/
  nodeOff : ∀ q ∈ T, Apart q (x, 120)
  /-- So is the block of the script. -/
  textOff : ∀ b ∈ scriptBlock d data.length, ∀ q ∈ T, Apart q b

/-- The object survives changes of the ranges. -/
theorem CoinSource.after (h : CoinSource p H T x value origin data d m)
    (step : Since H [] T c m heap) : CoinSource p H T x value origin data d heap := by
  have copy := step.copy h.taken h.nodeOff
  have part : Part (x + 80#64, 32) (x, 120) := part_slice (o := 80) (by omega)
  exact { h with
    taken := step.owned h.taken
    amount := (read_copied (copy_slice copy (o := 72) (k := 8) (by omega))).trans h.amount
    script := h.script.after (taken_part h.taken part) step
      (fun q mem => (h.nodeOff q mem).mono_right part) h.textOff h.valid
    code := (read_copied (copy_slice copy (o := 112) (k := 4) (by omega))).trans h.code }

/-- The bytes of the script. -/
theorem CoinSource.text (h : CoinSource p H T x value origin data d m) :
    Shown p.readable 1 (d, data.length) ∧ H.Owned m d data.length ∧
      (∀ q ∈ T, Apart q (d, data.length)) := by
  rcases h.script.place with ⟨short, rfl⟩ | ⟨long, -, own, live⟩
  · have part : Part (x + 80#64, data.length) (x, 120) := part_slice (o := 80) (by omega)
    exact ⟨(owned_slice h.own (o := 80) (k := data.length) (by omega)).toShown,
      taken_part h.taken part, fun q mem => (h.nodeOff q mem).mono_right part⟩
  · exact ⟨own.toShown, Heap.block_owned live, h.textOff _ (mem_block.mpr ⟨long, rfl⟩)⟩

/-- A coin. -/
theorem CoinSource.ofCoin {coin : Coin} (coin_ : TempCoin p H (x + 72#64) coin d m)
    (own : Owned p.readable p.writable 8 (x, 120)) (taken : H.Owned m x 120)
    (few : coin.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (nodeOff : ∀ q ∈ T, Apart q (x, 120)) (textOff : ∀ b ∈ coinBlock d coin, ∀ q ∈ T, Apart q b) :
    CoinSource p H T x coin.output.value.toBitVec
      (BitVec.ofNat 64 (coinCode coin.provenance)) coin.output.scriptPubKey.code.val d m := by
  obtain ⟨-, -, value, -, script, valid, origin, -⟩ := coin_
  rw [BitVec.add_assoc] at script origin
  exact ⟨own, taken, value, script, valid, origin, few, nodeOff, textOff⟩

/-- A spent coin. -/
theorem CoinSource.ofSpent (spent : readLE m (x + 72#64) 8 = value)
    (size : readLE m (x + 108#64) 4 = 0#64) (own : Owned p.readable p.writable 8 (x, 120))
    (taken : H.Owned m x 120) (nodeOff : ∀ q ∈ T, Apart q (x, 120)) :
    CoinSource p H T x value (readLE m (x + 112#64) 4) [] (x + 80#64) m := by
  refine ⟨own, taken, spent, ⟨?_, .inl ⟨by decide, rfl⟩, BitVec.isLt _, fun i lt =>
    absurd lt (Nat.not_lt_zero i)⟩, fun b mem => absurd (mem_block.mp mem).1 (by decide), rfl,
    by decide, nodeOff, fun b mem => absurd (mem_block.mp mem).1 (by decide)⟩
  rw [BitVec.add_assoc]
  exact size

end BtcLean.Impl.ISA.RV64.Chain

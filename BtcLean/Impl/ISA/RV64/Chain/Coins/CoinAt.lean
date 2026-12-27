import BtcLean.Chainstate.Coin
import BtcLean.Impl.ISA.RV64.Chain.HeldScript

/-!
# A coin in memory

`Coin` has 48 bytes: the amount, the script object and one word with the height
and the coinbase flag. The amount -1 marks a coin that is spent.

Checked claims:

* `CoinAt.after`: a coin survives changes of other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a s : Word} {coin : Coin}
  {T : List (Word × Nat)} {k : Nat} {m heap : Memory}

/-- The amount of a coin that is spent. -/
abbrev spentValue : Word := 18446744073709551615#64

/-- The word with the height and the coinbase flag. -/
def coinCode (origin : Provenance) : Nat := 2 * origin.height + origin.coinbase.toNat

/-- The coin at `a`. The bytes of its script are at `s`. -/
structure CoinAt (p : Permissions) (H : Heap (Data p)) (a : Word) (coin : Coin) (s : Word)
    (m : Memory) : Prop where
  /-- The object can be read. -/
  object : Shown p.readable 8 (a, 48)
  /-- The object is in use. -/
  taken : H.Owned m a 48
  /-- The amount. -/
  value : readLE m a 8 = coin.output.value.toBitVec
  /-- It is not the mark of a spent coin. -/
  unspent : coin.output.value.toBitVec ≠ spentValue
  /-- The script. -/
  script : HeldScript p H (a + 8#64) coin.output.scriptPubKey.code.val s m
  /-- The height and the coinbase flag. -/
  origin : readLE m (a + 40#64) 4 = BitVec.ofNat 64 (coinCode coin.provenance)
  /-- The height has 31 bits. -/
  high : coin.provenance.height < 2 ^ 31

/-- A coin survives changes of other ranges. -/
theorem CoinAt.after (h : CoinAt p H a coin s m) (step : Since H [] T k m heap)
    (one : ∀ q ∈ T, Apart q (a, 48))
    (two : ∀ q ∈ T, Apart q (s, coin.output.scriptPubKey.code.val.length)) :
    CoinAt p H a coin s heap := by
  obtain ⟨object, taken, value, unspent, script, origin, high⟩ := h
  have copy := step.copy taken one
  have part : Part (a + 8#64, 32) (a, 48) := by region
  have first : readLE heap a 8 = readLE m a 8 := by rv_fact
  have last : readLE heap (a + 40#64) 4 = readLE m (a + 40#64) 4 := by rv_fact
  exact ⟨object, step.owned taken, first.trans value, unspent,
    script.after step (fun q mem => (one q mem).mono_right part) two, last.trans origin, high⟩

end BtcLean.Impl.ISA.RV64.Chain

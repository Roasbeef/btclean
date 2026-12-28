import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData

/-!
# The data object after the hashes

A script check reads the list of spent outputs and the hashes of the transaction from the data
object.

Checked claims:

* `HashedData` states what a script check reads from the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open ShaReply (argument)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- The object at `d` has the hashes of `tx` and the outputs `coins` in a block at `b`. -/
structure HashedData (p : Permissions) (H : Heap (Data p)) (d : Word) (tx : Tx) (coins : List Coin)
    (b : Word) (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The vector of spent outputs starts at `b`. -/
  first : readLE m (d + 264#64) 8 = b
  /-- The vector has one record of 40 bytes for each coin. -/
  last : readLE m (d + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- The flag for the spent outputs is set. -/
  present : readLE m (d + 288#64) 1 = 1#64
  /-- The records have the scripts in blocks of their own. -/
  spent : OutputsAt p H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The hashes for version 0 witness programs. -/
  segwit : UsesSegwit tx coins → SegwitHashes d tx.body m
  /-- The hashes for taproot. -/
  taproot : UsesTaproot tx coins → TaprootHashes d tx.body (coins.map (·.output)) m

/-- The facts survive a step that keeps the data object and the vector. -/
theorem HashedData.copied {p : Permissions} {H : Heap (Data p)} {d b : Word} {tx : Tx}
    {coins : List Coin} {outs : List (List UInt8 × Word)} {m heap : Memory}
    (h : HashedData p H d tx coins b outs m) (data : Copy m heap d d 296)
    (spent : OutputsAt p H b outs heap) (vector : Copy m heap b b (40 * coins.length)) :
    HashedData p H d tx coins b outs heap := by
  have field (o n : Nat) (fit : o + n ≤ 296) :
      readLE heap (d + BitVec.ofNat 64 o) n = readLE m (d + BitVec.ofNat 64 o) n :=
    read_copied fun i lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact data (o + i) (by omega)
  have digest (o : Nat) (fit : o + 32 ≤ 296) :
      argument heap (d + BitVec.ofNat 64 o) 32#64 = argument m (d + BitVec.ofNat 64 o) 32#64 := by
    refine congrArg List.ofFn (funext fun i => congrArg UInt8.ofBitVec ?_)
    have : i.val < 32 := i.isLt
    rw [word, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact data (o + i.val) (by omega)
  have d0 : argument heap d 32#64 = argument m d 32#64 := by simpa using digest 0 (by decide)
  refine
    { first := (field 264 8 (by decide)).trans h.first
      last := (field 272 8 (by decide)).trans h.last
      present := (field 288 1 (by decide)).trans h.present
      spent := spent
      scripts := h.scripts
      amounts := fun j lt => ?_
      segwit := fun uses => ?_
      taproot := fun uses => ?_ }
  · refine (read_copied fun i lt' => ?_).trans (h.amounts j lt)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact vector _ (by omega)
  · obtain ⟨one, two, three, four⟩ := h.segwit uses
    exact ⟨(field 257 1 (by decide)).trans one, (digest 161 (by decide)).trans two,
      (digest 193 (by decide)).trans three, (digest 225 (by decide)).trans four⟩
  · have hashes := h.taproot uses
    exact ⟨(field 160 1 (by decide)).trans hashes.1, d0.trans hashes.2.1,
      (digest 32 (by decide)).trans hashes.2.2.1, (digest 64 (by decide)).trans hashes.2.2.2.1,
      (digest 96 (by decide)).trans hashes.2.2.2.2.1,
      (digest 128 (by decide)).trans hashes.2.2.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Chain

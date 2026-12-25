import BtcLean.Impl.ISA.Core.Bip143.OutputRow
import BtcLean.Script.Sighash.Taproot

/-!
  # The caller's prepared Taproot hashes

  Core computes the five BIP341 hashes over a transaction once and passes
  them in an object together with the spent outputs. Two bytes of the
  object tell that both parts are ready.

  Checked claims:
  * The object survives every write in the stack block.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot
open BtcLean.Serialize
open Bip143 (OutputRow)
open ShaReply (argument)

/-- A PrecomputedTransactionData object with its BIP341 part ready. The
signed input spends `out`, whose record is at `coin`. -/
structure Prepared (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (cache coin data : Word) (i : Nat) (body : TxBody) (outs : List TxOut) (out : TxOut) :
    Prop where
  /-- The object is a caller range. -/
  area : Foreign ok z sp cache 289
  /-- It is aligned. -/
  even : cache.toNat % 8 = 0
  /-- The hashes are ready. -/
  ready : readLE m (cache + 160#64) 1 = 1
  /-- The spent outputs are ready. -/
  spent : readLE m (cache + 288#64) 1 = 1
  /-- The first hash covers every outpoint. -/
  prevouts : argument m cache 32#64 = shaPrevouts (inputCommitments body)
  /-- The second hash covers every sequence number. -/
  sequences : argument m (cache + 32#64) 32#64 = shaSequences (inputCommitments body)
  /-- The third hash covers every output. -/
  outputs : argument m (cache + 64#64) 32#64 = shaOutputs body.outputs.val
  /-- The fourth hash covers the amount of every spent output. -/
  amounts : argument m (cache + 96#64) 32#64 = shaAmounts outs
  /-- The fifth hash covers the script of every spent output. -/
  scripts : argument m (cache + 128#64) 32#64 = shaScriptPubKeys outs
  /-- There is one spent output for each input. -/
  count : outs.length = body.inputs.val.length
  /-- The signed input spends `out`. -/
  signed : outs[i]? = some out
  /-- The vector of spent outputs has 40-byte records. -/
  rows : readLE m (cache + 264#64) 8 + word (40 * i) = coin
  /-- The record is aligned. -/
  rowEven : coin.toNat % 8 = 0
  /-- It holds the spent output. -/
  record : OutputRow ok z sp m coin data out

variable {ok : Word → Prop} {z : Word × Nat} {sp cache coin data : Word} {m heap : Memory}
  {os : List (Word × Nat)} {i : Nat} {body : TxBody} {outs : List TxOut} {out : TxOut}

/-- The object survives every write in the block. -/
theorem Prepared.after (h : Prepared ok z sp m cache coin data i body outs out)
    (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    Prepared ok z sp heap cache coin data i body outs out := by
  have field (o k : Nat) (fits : o + k ≤ 289) := (h.area.field o k fits).keep keep fit
  have hash (o : Nat) (fits : o + 32 ≤ 289) :
      argument heap (cache + BitVec.ofNat 64 o) 32#64 =
        argument m (cache + BitVec.ofNat 64 o) 32#64 :=
    keep.argument ((h.area.field o 32 fits).2.clear fit)
  exact { h with
    ready := (field 160 1 (by decide)).trans h.ready
    spent := (field 288 1 (by decide)).trans h.spent
    prevouts := (keep.argument ((h.area.head 32 (by decide)).2.clear fit)).trans h.prevouts
    sequences := (hash 32 (by decide)).trans h.sequences
    outputs := (hash 64 (by decide)).trans h.outputs
    amounts := (hash 96 (by decide)).trans h.amounts
    scripts := (hash 128 (by decide)).trans h.scripts
    rows := by rw [field 264 8 (by decide)]; exact h.rows
    record := h.record.after keep fit }

end BtcLean.Impl.ISA.Core.Bip341

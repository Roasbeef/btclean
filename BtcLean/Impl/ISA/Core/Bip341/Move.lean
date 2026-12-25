import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.ObjectMove

/-!
  # The BIP341 objects seen from a deeper call

  A caller describes its transaction and the prepared hashes relative to
  its own stack. A callee has another stack block and a later memory.

  Checked claims:
  * Both descriptions carry over if every caller range still has its bytes.
-/

namespace BtcLean.Impl.ISA.Core.Bip341

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open ShaReply (argument)

variable {ok ok' : Word → Prop} {z z' : Word × Nat} {sp sp' tx row cache coin data : Word}
  {m heap : Memory} {i : Nat} {body : TxBody} {input : TxIn} {outs : List TxOut} {out : TxOut}

/-- The transaction carries over. -/
theorem Operands.move (h : Operands ok z sp m tx row i body input)
    (go : Moves ok z sp m ok' z' sp' heap) : Operands ok' z' sp' heap tx row i body input := by
  have field (o k : Nat) (fits : o + k ≤ 56) := go.read (h.header.field o k fits)
  have first := go.read (h.header.head 8 (by decide))
  exact { h with
    header := go.range _ _ h.header
    version := field 48 4 (by decide) ▸ h.version
    lockTime := field 52 4 (by decide) ▸ h.lockTime
    rows := first ▸ h.rows
    inputGap := by rw [field 8 8 (by decide), first]; exact h.inputGap
    outputGap := by rw [field 32 8 (by decide), field 24 8 (by decide)]; exact h.outputGap
    record := go.range _ _ h.record
    txid := (go.argument (h.record.head 32 (by decide))).trans h.txid
    vout := go.read (h.record.field 32 4 (by decide)) ▸ h.vout
    sequence := go.read (h.record.field 72 4 (by decide)) ▸ h.sequence
    output := fun out at_ => by
      obtain ⟨a, data, eq, even, rec⟩ := h.output out at_
      exact ⟨a, data, by rw [field 24 8 (by decide)]; exact eq, even, rec.move go⟩ }

/-- The prepared hashes carry over. -/
theorem Prepared.move (h : Prepared ok z sp m cache coin data i body outs out)
    (go : Moves ok z sp m ok' z' sp' heap) :
    Prepared ok' z' sp' heap cache coin data i body outs out := by
  have field (o k : Nat) (fits : o + k ≤ 289) := go.read (h.area.field o k fits)
  have hash (o : Nat) (fits : o + 32 ≤ 289) :
      argument heap (cache + BitVec.ofNat 64 o) 32#64 =
        argument m (cache + BitVec.ofNat 64 o) 32#64 := go.argument (h.area.field o 32 fits)
  exact { h with
    area := go.range _ _ h.area
    ready := (field 160 1 (by decide)).trans h.ready
    spent := (field 288 1 (by decide)).trans h.spent
    prevouts := (go.argument (h.area.head 32 (by decide))).trans h.prevouts
    sequences := (hash 32 (by decide)).trans h.sequences
    outputs := (hash 64 (by decide)).trans h.outputs
    amounts := (hash 96 (by decide)).trans h.amounts
    scripts := (hash 128 (by decide)).trans h.scripts
    rows := by rw [field 264 8 (by decide)]; exact h.rows
    record := h.record.move go }

end BtcLean.Impl.ISA.Core.Bip341

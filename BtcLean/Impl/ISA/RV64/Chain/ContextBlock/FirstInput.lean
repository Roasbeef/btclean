import BtcLean.Consensus.CoinbaseHeight
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The first input of a block in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {o v t i : Word} {bytes : List UInt8} {m heap : Memory}

/-- The transactions of the block at `o` begin at `v`. The first one is at `t`, and its first input
at `i` has the script `bytes`. -/
structure FirstInput (p : Permissions) (o v t i : Word) (bytes : List UInt8) (m : Memory) :
    Prop where
  /-- The vector of the transactions. -/
  header : Given p 8 (o + 80#64, 24)
  /-- Its first record. -/
  first : readLE m (o + 80#64) 8 = v
  /-- The record of the first transaction. -/
  entry : Given p 8 (v, 16)
  /-- The first transaction. -/
  tx : readLE m v 8 = t
  /-- The vector of its inputs. -/
  inputs : Given p 8 (t, 24)
  /-- Its first record. -/
  input : readLE m t 8 = i
  /-- The script. -/
  script : ScriptAt p (i + 40#64) bytes m

/-- The first input survives changes of writable bytes. -/
theorem FirstInput.frozen (h : FirstInput p o v t i bytes m) (keep : Frozen p m heap) :
    FirstInput p o v t i bytes heap :=
  { h with
    first := (h.header.first keep 8 (by decide)).trans h.first
    tx := (h.entry.first keep 8 (by decide)).trans h.tx
    input := (h.inputs.first keep 8 (by decide)).trans h.input
    script := h.script.frozen keep }

/-- A block with an input has a first one. -/
theorem first_input {b : BtcLean.Block} (txs : TxsAt p (o + 80#64) b.txs.val m)
    (some : b.txs.val ≠ []) (spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []) :
    ∃ v t i, FirstInput p o v t i b.firstScriptSig m := by
  obtain ⟨v, first, -, -, rows⟩ := txs.rows
  have header := txs.header
  unfold BtcLean.Block.firstScriptSig
  clear txs
  generalize b.txs.val = txs at *
  rcases txs with _ | ⟨tx, txs⟩
  · exact absurd rfl some
  obtain ⟨t, target, object⟩ := rows.1.target
  obtain ⟨i, input, -, -, rows'⟩ := object.inputs.rows
  have spends := spends tx rfl
  have inputs := object.inputs.header
  simp only [List.head?_cons, Option.bind_some]
  clear object
  generalize tx.body.inputs.val = xs at *
  rcases xs with _ | ⟨x, xs⟩
  · exact absurd rfl spends
  exact ⟨v, t, i, header, first, rows.1.record, target, inputs, input, rows'.1.script⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock

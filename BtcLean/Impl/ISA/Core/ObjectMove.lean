import BtcLean.Impl.ISA.Core.LegacyObject
import BtcLean.Impl.ISA.Core.ScriptObject
import BtcLean.Impl.ISA.Core.Bip143.Cached

/-!
  # Caller objects seen from a deeper call

  A caller describes its transaction relative to its own stack. A callee
  has another stack pointer, a smaller stack block and a later memory.
  The description carries over if every caller range still has its bytes.

  Checked claims:
  * The transaction, its records and the prepared hashes carry over.
  * The same transaction supplies the operands of a BIP143 call.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.StackBlock
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Every caller range of the first view is one of the second view, with
the same bytes. -/
structure Moves (ok : Word → Prop) (z : Word × Nat) (sp : Word) (m : Memory)
    (ok' : Word → Prop) (z' : Word × Nat) (sp' : Word) (heap : Memory) : Prop where
  /-- The range is a caller range in the second view. -/
  range : ∀ a n, Foreign ok z sp a n → Foreign ok' z' sp' a n
  /-- Its bytes are the same. -/
  byte : ∀ a, Foreign ok z sp a 1 → heap a = m a

variable {ok ok' : Word → Prop} {z z' : Word × Nat} {sp sp' a : Word} {m heap : Memory} {n : Nat}
  {row data tx script cache amt : Word} {body : TxBody}

/-- Each byte of a longer range is the same. -/
theorem Moves.at_ (h : Moves ok z sp m ok' z' sp' heap) (own : Foreign ok z sp a n) {i : Nat}
    (lt : i < n) : heap (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) :=
  h.byte _ (own.field i 1 lt)

/-- A load is the same. -/
theorem Moves.read (h : Moves ok z sp m ok' z' sp' heap) (own : Foreign ok z sp a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (own.head n (Nat.le_succ n))]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (h.at_ own (Nat.lt_succ_self n))

/-- A string is the same. -/
theorem Moves.argument {len : Word} (h : Moves ok z sp m ok' z' sp' heap)
    (own : Foreign ok z sp a len.toNat) :
    ShaReply.argument heap a len = ShaReply.argument m a len := by
  unfold ShaReply.argument
  exact congrArg List.ofFn (funext fun i => congrArg UInt8.ofBitVec (h.at_ own i.isLt))

/-- An input record carries over. -/
theorem Legacy.InputRow.move {x : TxIn} (h : InputRow ok z sp m row x)
    (go : Moves ok z sp m ok' z' sp' heap) : InputRow ok' z' sp' heap row x :=
  ⟨go.range _ _ h.record, (go.argument (h.record.head 32 (by decide))).trans h.txid,
    go.read (h.record.field 32 4 (by decide)) ▸ h.vout,
    go.read (h.record.field 72 4 (by decide)) ▸ h.sequence⟩

/-- An output record carries over. -/
theorem Bip143.OutputRow.move {x : TxOut} (h : OutputRow ok z sp m row data x)
    (go : Moves ok z sp m ok' z' sp' heap) : OutputRow ok' z' sp' heap row data x := by
  have len : (word x.scriptPubKey.code.val.length).toNat = x.scriptPubKey.code.val.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := go.read (h.record.field 36 4 (by decide))
  have lead := go.read (h.record.field 8 8 (by decide))
  refine ⟨go.range _ _ h.record, (go.read (h.record.head 8 (by decide))).trans h.value, ?_,
    h.small, go.range _ _ h.payload, (go.argument (by rw [len]; exact h.payload)).trans h.script⟩
  exact h.form.imp (fun f => ⟨size.trans f.1, f.2⟩) fun f => ⟨size.trans f.1, lead.trans f.2⟩

/-- The transaction carries over. -/
theorem Legacy.Object.move (h : Legacy.Object ok z sp m tx body)
    (go : Moves ok z sp m ok' z' sp' heap) : Legacy.Object ok' z' sp' heap tx body := by
  have at0 : readLE heap tx 8 = readLE m tx 8 := go.read (h.header.head 8 (by decide))
  have at8 : readLE heap (tx + 8#64) 8 = readLE m (tx + 8#64) 8 :=
    go.read (h.header.field 8 8 (by decide))
  have at24 : readLE heap (tx + 24#64) 8 = readLE m (tx + 24#64) 8 :=
    go.read (h.header.field 24 8 (by decide))
  have at32 : readLE heap (tx + 32#64) 8 = readLE m (tx + 32#64) 8 :=
    go.read (h.header.field 32 8 (by decide))
  refine ⟨go.range _ _ h.header, go.read (h.header.field 48 4 (by decide)) ▸ h.version,
    go.read (h.header.field 52 4 (by decide)) ▸ h.lockTime, ?_, h.inputCount, ?_, h.outputCount,
    fun j x found => ?_, fun n x found => ?_⟩
  · rw [at8, at0]
    exact h.inputGap
  · rw [at32, at24]
    exact h.outputGap
  · rw [at0]
    exact (h.input j x found).move go
  · rw [at24]
    obtain ⟨data, row⟩ := h.output n x found
    exact ⟨data, row.move go⟩

/-- The prepared hashes carry over. -/
theorem Bip143.Cached.move (h : Cached ok z sp m cache body)
    (go : Moves ok z sp m ok' z' sp' heap) : Cached ok' z' sp' heap cache body :=
  ⟨h.some, go.range _ _ h.area,
    (go.read (h.part 257 1 (by decide) (by decide))).trans h.ready,
    (go.argument (h.part 161 32 (by decide) (by decide))).trans h.prevouts,
    (go.argument (h.part 193 32 (by decide) (by decide))).trans h.sequences,
    (go.argument (h.part 225 32 (by decide) (by decide))).trans h.outputs⟩

/-- The operands of a BIP143 call come from the same transaction. -/
theorem Legacy.Object.operands {i : Nat} {input : TxIn} {code : List UInt8} {amount : UInt64}
    (h : Legacy.Object ok z sp m tx body) (signed : body.inputs.val[i]? = some input)
    (obj : ScriptObject ok z sp m script data code) (money : Foreign ok z sp amt 8)
    (value : readLE m amt 8 = amount.toBitVec) :
    Bip143.Operands ok z sp m tx (readLE m tx 8 + word (104 * i)) script data amt i body input
      code amount :=
  have row := h.input i input signed
  ⟨h.header, h.version, h.lockTime, rfl, signed, row.record, row.txid, row.vout, row.sequence,
    obj.object, obj.form, obj.small, obj.payload, obj.bytes, money, value⟩

end BtcLean.Impl.ISA.Core

import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.RV64.SchnorrHashHeaded
import BtcLean.Impl.ISA.RV64.SchnorrHashInput

/-!
  # The data of the signed input in the RV64 Taproot signature hash

  This joins the blocks for the outpoint, the spent output and the
  sequence number, or the one block for the index.

  Checked claims:
  * The context receives the data of the signed input for every hash
    type.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache coin data tx row : Word} {m : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {outs : List TxOut} {out : TxOut} {bytes : List UInt8}

/-- The registers that the rest of the routine reads. -/
def stable : List Nat := [3, 4, 8, 9, 19, 20, 23, 24, 26, 27]

/-- An encoded output is shorter than 2^32 bytes. -/
theorem output_short (small : out.scriptPubKey.code.val.length < 2 ^ 31) :
    (Codec.encode out).length < 2 ^ 32 := by
  change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
  rw [← Script.Sighash.serializeScriptCode_eq_encode]
  have := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
  have : (Codec.encode out.value).length = 8 := rfl
  simp only [List.length_append, Script.Sighash.serializeScriptCode]
  omega

/-- The data of the signed input is appended. -/
theorem pointed (env : Env routine p sp m)
    (ops : Operands p.readable routine.zone sp m tx row i body input)
    (cached : Prepared p.readable routine.zone sp m cache coin data i body outs out)
    (h : At sp m g bytes k 384#64 t) (ctx : g 24 = sp + ctxAt) (header : g 8 = tx)
    (hashes : g 18 = cache) (type : g 21 = signs kind)
    (index : (g 22).truncate 32 = BitVec.ofNat 32 i) (number : g 26 = word i)
    (room : k + 2 ^ 34 < 2 ^ 64)
    (next : ∀ u g', (∀ j ∈ stable, g' j = g j) →
      At sp m g' (bytes ++ signedInput input out kind i) (k + 2 ^ 33) 400#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold signedInput at next
  refine Served.block (inputSite h.toPoint (h.live env) type) fun t0 h0 => ?_
  cases any : anyoneCanPay kind with
  | false =>
    rw [any, ite_eq_right (by decide)] at h0
    rw [any, ite_eq_right (by decide)] at next
    have at_ : At sp m g bytes k 388#64 t0 := ⟨⟨h0.1, h0.2 ▸ h.data⟩, h.size⟩
    exact at_.copied env (indexSite at_.toPoint (at_.live env) ctx rfl)
      (word_copy _ _ (x := UInt32.ofNat i) index)
      (fun u hu => next u g (fun _ _ => rfl) (hu.weaken (by omega))) (by omega)
  | true =>
    rw [any, ite_eq_left rfl] at h0
    rw [any, ite_eq_left rfl] at next
    have at_ : At sp m g bytes k 628#64 t0 := ⟨⟨h0.1, h0.2 ▸ h.data⟩, h.size⟩
    have first := ops.header.head 8 (by decide)
    have rows {u : State} (keep : Changes (spots sp writing) m u.mem) :
        readLE u.mem tx 8 + word (104 * i) = row := by
      rw [first.keep keep (by decide)]
      exact ops.rows
    have vout := ops.record.field 32 4 (by decide)
    have seq := ops.record.field 72 4 (by decide)
    have table := cached.area.field 264 8 (by decide)
    refine at_.direct env (outpointSite at_.toPoint (at_.live env) ctx header number
      (rows at_.mem) ⟨ops.even, first.1⟩) (ops.record.head 32 (by decide)) ops.txid
      (fun t1 h1 => ?_) (by omega)
    refine h1.copied env (voutSite (row := row) h1.toPoint (h1.live env) ctx rfl
      (vout.load ops.rowEven (by decide))) (word_copy _ _ (x := input.prevout.vout)
        (signed_field ?_)) (fun t2 h2 => ?_) (by omega)
    · rw [vout.keep h1.mem (by decide)]
      exact ops.vout
    have short := output_short cached.record.small
    have size := h2.size
    refine h2.output (main env) (by decide) (coinSite h2.toPoint (h2.live env) ctx hashes number
      (by rw [table.keep h2.mem (by decide)]; exact cached.rows)
      (table.load cached.even (by decide))
      ⟨cached.rowEven, (cached.record.record.head 8 (by decide)).1⟩) cached.record
      cached.rowEven (by omega) (by decide) fun t3 h3 => ?_
    have h3' : At sp m (located g i row) _ (k + 32 + 4 + 2 ^ 32) 694#64 t3 :=
      ⟨h3, by rw [List.length_append]; omega⟩
    refine h3'.copied env (sequenceSite h3'.toPoint (h3'.live env) ctx header rfl
      (rows h3'.mem) ⟨ops.even, first.1⟩ (seq.load ops.rowEven (by decide)))
      (word_copy _ _ (x := input.sequence) (signed_field ?_)) (fun t4 h4 => ?_) (by omega)
    · rw [seq.keep h3'.mem (by decide)]
      exact ops.sequence
    refine Served.block (inputJump h4.toPoint (h4.live env)) fun t5 h5 => ?_
    refine next t5 (located g i row) ?_ ⟨⟨h5.1, ?_⟩, ?_⟩
    · simp [stable, located, BtcLean.Impl.Btcd.RiscV.put]
    · rw [h5.2]
      simpa only [List.append_assoc] using h4.data
    · have := h4.size
      simp only [List.append_assoc] at this ⊢
      omega

end BtcLean.Impl.ISA.RV64.SchnorrHash

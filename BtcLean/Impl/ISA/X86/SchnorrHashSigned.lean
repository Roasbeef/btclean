import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.X86.SchnorrHashHeaded
import BtcLean.Impl.ISA.X86.SchnorrHashInput
import BtcLean.Impl.ISA.X86.SchnorrHashShare

/-!
  # The data of the signed input in the x86-64 Taproot signature hash

  This joins the blocks for the outpoint, the spent output and the
  sequence number, or the one block for the index.

  Checked claims:
  * The context receives the data of the signed input for every hash
    type.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spotStore)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs cache coin data tx row : Word} {m l : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {outs : List TxOut} {out : TxOut} {bytes : List UInt8} {present : Bool}

/-- An encoded output is shorter than 2^32 bytes. -/
theorem output_short (small : out.scriptPubKey.code.val.length < 2 ^ 31) :
    (Codec.encode out).length < 2 ^ 32 := by
  change (Codec.encode out.value ++ Codec.encode out.scriptPubKey).length < _
  rw [← Script.Sighash.serializeScriptCode_eq_encode]
  have := CompactSize.encode_length_le (UInt64.ofNat out.scriptPubKey.code.val.length)
  have : (Codec.encode out.value).length = 8 := rfl
  simp only [List.length_append, Script.Sighash.serializeScriptCode]
  omega

/-- The slots that the last fields read. They hold the address of the
main context, the output type and the annex byte. -/
def Late (l : Memory) (sp : Word) (kind : UInt8) (present : Bool) : Prop :=
  readLE l (sp + 8#64) 8 = sp + ctxAt ∧ readLE l (sp + 27#64) 1 = scope kind ∧
    readLE l (sp + 28#64) 1 = flagged present

/-- Every stage reads them. -/
theorem At.late {off : Word} (h : At sp fs m l g bytes k off t) (s : Late l sp kind present) :
    Late t.mem sp kind present := ⟨h.slot.trans s.1, h.slot.trans s.2.1, h.slot.trans s.2.2⟩

/-- The record of the input leaves them intact. -/
private theorem located_slots (m : Memory) (sp : Word) (i : Nat) (row : Word) :
    readLE (located m sp i row) (sp + 32#64) 8 = row ∧
      readLE (located m sp i row) (sp + 40#64) 8 = word (104 * i) ∧
      (Late m sp kind present → Late (located m sp i row) sp kind present) := by
  unfold Late located
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and, imp_self]

/-- Only slots change. -/
private theorem located_changes (m : Memory) (sp : Word) (i : Nat) (row : Word) :
    Changes (spots sp spilling) m (located m sp i row) :=
  (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _).trans
    (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _)

/-- The data of the signed input is appended. Only R14 may change. -/
theorem pointed (env : Env routine p sp m)
    (ops : Operands (user p) routine.zone sp m tx row i body input)
    (cached : Prepared (user p) routine.zone sp m cache coin data i body outs out)
    (h : At sp fs m l g bytes k 608#64 t) (slots : Slots l sp kind)
    (annexed : readLE l (sp + 28#64) 1 = flagged present)
    (index : readLE l (sp + 32#64) 4 = word i) (header : g 3 = tx) (hashes : g 14 = cache)
    (number : g 13 = word i) (room : k + 2 ^ 34 < 2 ^ 64)
    (next : ∀ u heap v, Late heap sp kind present →
      At sp fs m heap (put g 14 v) (bytes ++ signedInput input out kind i) (k + 2 ^ 33) 647#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold signedInput at next
  have late : Late l sp kind present := ⟨slots.1, slots.2.1, annexed⟩
  refine Served.block (inputTest (h.toPoint.rebase []) (h.live env) (h.slots slots).2.2)
    fun t0 h0 => ?_
  obtain ⟨pt, -, r1⟩ := h0
  have h0 := h.same pt
  have now := h0.late late
  rw [h.slot, index] at r1
  cases any : anyoneCanPay kind with
  | false =>
    rw [any, ite_eq_right (by decide)] at h0
    rw [any, ite_eq_right (by decide)] at next
    refine h0.copied env (indexSite h0.toPoint (h0.live env) now.1)
      (word_copy _ _ (x := UInt32.ofNat i) ?_)
      (fun u hu => next u l (g 14) late (by rw [put_same]; exact hu.weaken (by omega))) (by omega)
    rw [r1]
    simp [resize, word, UInt32.ofNat]
  | true =>
    rw [any, ite_eq_left rfl] at h0
    rw [any, ite_eq_left rfl] at next
    have first := ops.header.head 8 (by decide)
    have rows {u : State} (keep : Changes (spots sp working) m u.mem) :
        readLE u.mem tx 8 + word (104 * i) = row := by
      rw [first.keep keep (by decide)]
      exact ops.rows
    have vout := ops.record.field 32 4 (by decide)
    have seq := ops.record.field 72 4 (by decide)
    have table := cached.area.field 264 8 (by decide)
    obtain ⟨c32, c40, keep⟩ := located_slots (kind := kind) (present := present) t0.mem sp i row
    replace late := keep now
    refine h0.spillDirect env (outpointSite h0.toPoint (h0.live env) now.1 header number
      (rows h0.mem) first.1) (located_changes _ _ _ _) (ops.record.head 32 (by decide)) ops.txid
      (fun t1 h1 => ?_) (by omega)
    refine h1.copied env (voutSite (row := row) h1.toPoint (h1.live env) (h1.late late).1
      (h1.slot.trans c32) vout.1) (word_copy _ _ (x := input.prevout.vout)
        (half_field ?_)) (fun t2 h2 => ?_) (by omega)
    · rw [vout.keep h1.mem (by decide)]
      exact ops.vout
    have short := output_short cached.record.small
    have size := h2.size
    refine h2.output (main env) (by decide) (coinSite h2.toPoint (h2.live env) (h2.late late).1
      hashes number (by rw [table.keep h2.mem (by decide)]; exact cached.rows) table.1
      (cached.record.record.head 8 (by decide)).1) cached.record
      (by omega) (by decide) fun t3 h3 change => ?_
    have h3' : At sp fs m _ (put g 14 (sp + ctxAt)) _ (k + 32 + 4 + 2 ^ 32) 1169#64 t3 :=
      ⟨h3, by rw [List.length_append]; omega,
        h2.locals.trans (change.mono (by simp [spent, spots, writing]))⟩
    refine h3'.copied env (sequenceSite h3'.toPoint (h3'.live env) rfl header
      (h3'.slot.trans c40) (rows h3'.mem) first.1 seq.1)
      (word_copy _ _ (x := input.sequence) (half_field ?_)) (fun t4 h4 => ?_) (by omega)
    · rw [seq.keep h3'.mem (by decide)]
      exact ops.sequence
    refine Served.block (inputJump (h4.toPoint.rebase []) (h4.live env)) fun t5 h5 => ?_
    refine next t5 _ (sp + ctxAt) late ?_
    have done := (h4.same h5.1).weaken (j := k + 2 ^ 33) (by omega)
    simpa only [List.append_assoc] using done

end BtcLean.Impl.ISA.X86.SchnorrHash

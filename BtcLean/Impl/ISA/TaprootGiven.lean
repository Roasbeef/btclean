import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.Spend.BodySpan
import BtcLean.Impl.ISA.TaprootArgs
import BtcLean.Script.Sighash.Taproot

/-!
  # The arguments of the btcd BIP341 signature hash

  The caller passes the transaction, the cached hashes and a table of the
  spent outputs. This module states what they hold. Nothing here depends on
  the architecture.

  Checked claims:
  * The statement stays true while the bytes of the arguments stay the same.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize

/-- The slot of the table that belongs to the signed input. -/
def slot (v : Args) (i : Nat) : Word := v.prevs + word (8 * i)

/-- The arguments of one run. The spent outputs are `outs`. The function reads
the cached hashes or the table of spent outputs only for the hash types that
need them, and `most` bounds the message. -/
structure Given (p : Permissions) (I : Word → Prop) (m : Memory) (v : Args) (kind : UInt8)
    (i : Nat) (outs : List TxOut) (most : Nat) : Prop where
  /-- The transaction. -/
  tx : TxRead.Spans (fun x => p.readable x ∧ I x) m v.tx
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned m v.tx
  /-- The index names an input. -/
  index : v.index = word i ∧ i < TxRead.count m (v.tx + 8)
  /-- The hash type is a byte. -/
  type : v.hashType.toBitVec = kind.toBitVec.zeroExtend 32
  /-- Each input spends one output. -/
  spent : outs.length = TxRead.count m (v.tx + 8)
  /-- The hashes over all inputs. -/
  every : anyoneCanPay kind = false → v.hashes ≠ 0 ∧
    Span (fun x => p.readable x ∧ I x) (v.hashes + 96) 160 ∧
    ShaReply.argument m (v.hashes + 96) 32 =
      shaPrevouts (inputCommitments (TxRead.body m v.tx)) ∧
    ShaReply.argument m (v.hashes + 224) 32 = shaAmounts outs ∧
    ShaReply.argument m (v.hashes + 192) 32 = shaScriptPubKeys outs ∧
    ShaReply.argument m (v.hashes + 128) 32 =
      shaSequences (inputCommitments (TxRead.body m v.tx))
  /-- The hash over all outputs. -/
  outputs : isNone kind = false → isSingle kind = false → v.hashes ≠ 0 ∧
    Span (fun x => p.readable x ∧ I x) (v.hashes + 160) 32 ∧
    ShaReply.argument m (v.hashes + 160) 32 = shaOutputs (TxRead.body m v.tx).outputs.val
  /-- The output that the signed input spends. -/
  prev : anyoneCanPay kind = true → i < v.count.toNat ∧ v.count.toNat < 2 ^ 63 ∧
    (slot v i).toNat % 8 = 0 ∧ Span (fun x => p.readable x ∧ I x) (slot v i) 8 ∧
    readLE m (slot v i) 8 ≠ 0 ∧ (readLE m (slot v i) 8).toNat % 8 = 0 ∧
    Span (fun x => p.readable x ∧ I x) (readLE m (slot v i) 8) 32 ∧
    Span (fun x => p.readable x ∧ I x) (readLE m (readLE m (slot v i) 8 + 8) 8)
      (TxRead.count m (readLE m (slot v i) 8 + 8)) ∧
    400 + TxRead.count m (readLE m (slot v i) 8 + 8) ≤ most ∧
    outs[i]? = some (TxRead.output m (readLE m (slot v i) 8)) ∧
    TxRead.count m (readLE m (slot v i) 8 + 8) ≤
      (readLE m (readLE m (slot v i) 8 + 24) 8).toNat ∧
    (readLE m (readLE m (slot v i) 8 + 24) 8).toNat < 2 ^ 63
  /-- The script of the output that SINGLE commits to has a sufficient and legal
  capacity. -/
  single : isSingle kind = true → i < TxRead.count m (v.tx + 32) →
    TxRead.count m (TxRead.entry m (v.tx + 32) i + 8) < 2 ^ 59 ∧
      TxRead.count m (TxRead.entry m (v.tx + 32) i + 8) ≤
        (readLE m (TxRead.entry m (v.tx + 32) i + 24) 8).toNat ∧
      (readLE m (TxRead.entry m (v.tx + 32) i + 24) 8).toNat < 2 ^ 63
  /-- The bound leaves room for the pieces of a fixed size. -/
  most : 400 ≤ most

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {v : Args} {kind : UInt8}
  {i most : Nat} {outs : List TxOut}

/-- The arguments keep their meaning if their bytes stay the same. -/
theorem Given.kept (h : Given p I m v kind i outs most) (same : ∀ x, I x → heap x = m x)
    (sub : ∀ x, I x → J x) : Given p J heap v kind i outs most := by
  have both : ∀ x, p.readable x ∧ I x → heap x = m x := fun x h => same x h.2
  have more {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      Span (fun x => p.readable x ∧ J x) a n := span.mono fun x h => ⟨h.1, sub x h.2⟩
  have read {a : Word} {n : Nat} (span : Span (fun x => p.readable x ∧ I x) a n) :
      readLE heap a n = readLE m a n := read_kept both span
  have bytes {a : Word} (span : Span (fun x => p.readable x ∧ I x) a 32) :
      ShaReply.argument heap a 32 = ShaReply.argument m a 32 := by
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (both _ (span.2 j j.isLt))
  have header (off : Nat) (fits : off + 8 ≤ 64) :
      readLE heap (v.tx + word off) 8 = readLE m (v.tx + word off) 8 :=
    read (h.tx.header.field off 8 fits)
  have numIn : TxRead.count heap (v.tx + 8) = TxRead.count m (v.tx + 8) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 16 (by decide))
  have numOut : TxRead.count heap (v.tx + 32) = TxRead.count m (v.tx + 32) := by
    unfold TxRead.count
    rw [BitVec.add_assoc]
    exact congrArg BitVec.toNat (header 40 (by decide))
  have ins : ∀ j < TxRead.count m (v.tx + 8),
      TxRead.entry heap (v.tx + 8) j = TxRead.entry m (v.tx + 8) j := fun j lt => by
    have base : readLE heap (v.tx + 8) 8 = readLE m (v.tx + 8) 8 := header 8 (by decide)
    have cell := read (h.tx.ins.field (8 * j) 8 (by omega))
    rw [TxRead.entry, TxRead.entry, base]
    exact cell
  have outs' : ∀ j < TxRead.count m (v.tx + 32),
      TxRead.entry heap (v.tx + 32) j = TxRead.entry m (v.tx + 32) j := fun j lt => by
    have base : readLE heap (v.tx + 32) 8 = readLE m (v.tx + 32) 8 := header 32 (by decide)
    have cell := read (h.tx.outs.field (8 * j) 8 (by omega))
    rw [TxRead.entry, TxRead.entry, base]
    exact cell
  have body := h.tx.body both
  have tx := h.tx.kept both
  exact {
    tx := ⟨more tx.header, more tx.ins, more tx.outs, fun j hj => more (tx.input j hj),
      fun j hj => more (tx.output j hj), fun j hj => more (tx.unlock j hj),
      fun j hj => more (tx.lock j hj)⟩
    lined := {
      header := h.lined.header
      ins := by rw [show readLE heap (v.tx + 8) 8 = _ from header 8 (by decide)]; exact h.lined.ins
      outs := by
        rw [show readLE heap (v.tx + 32) 8 = _ from header 32 (by decide)]
        exact h.lined.outs
      input := fun j hj => by
        rw [numIn] at hj
        rw [ins j hj]
        exact h.lined.input j hj
      output := fun j hj => by
        rw [numOut] at hj
        rw [outs' j hj]
        exact h.lined.output j hj }
    index := by rw [numIn]; exact h.index
    type := h.type
    spent := by rw [numIn]; exact h.spent
    every := fun no => by
      obtain ⟨full, span, a, b, c, d⟩ := h.every no
      have part (off : Nat) (fits : off + 32 ≤ 160) :
          ShaReply.argument heap (v.hashes + word (96 + off)) 32 =
            ShaReply.argument m (v.hashes + word (96 + off)) 32 := by
        have inner := span.field off 32 fits
        rw [BitVec.add_assoc, show (96 : Word) + word off = word (96 + off) from
          (BitVec.ofNat_add 96 off).symm] at inner
        exact bytes inner
      rw [body]
      exact ⟨full, more span, (part 0 (by decide)).trans a, (part 128 (by decide)).trans b,
        (part 96 (by decide)).trans c, (part 32 (by decide)).trans d⟩
    outputs := fun none single => by
      obtain ⟨full, span, a⟩ := h.outputs none single
      rw [body]
      exact ⟨full, more span, (bytes span).trans a⟩
    prev := fun any => by
      obtain ⟨lt, few, even, cell, full, align, span, lock, short, out, cap⟩ := h.prev any
      have ptr := read cell
      have script : readLE heap (readLE m (slot v i) 8 + 8) 8 =
          readLE m (readLE m (slot v i) 8 + 8) 8 := read (span.field 8 8 (by decide))
      have size : TxRead.count heap (readLE m (slot v i) 8 + 8) =
          TxRead.count m (readLE m (slot v i) 8 + 8) := by
        unfold TxRead.count
        rw [BitVec.add_assoc]
        exact congrArg BitVec.toNat (read (span.field 16 8 (by decide)))
      rw [ptr, script, size, show readLE heap (readLE m (slot v i) 8 + 24) 8 = _ from
        read (span.field 24 8 (by decide))]
      exact ⟨lt, few, even, more cell, full, align, more span, more lock, short,
        out.trans (congrArg some (TxRead.output_kept both span lock).symm), cap⟩
    single := fun one lt => by
      rw [numOut] at lt
      rw [outs' i lt]
      have size : TxRead.count heap (TxRead.entry m (v.tx + 32) i + 8) =
          TxRead.count m (TxRead.entry m (v.tx + 32) i + 8) := by
        unfold TxRead.count
        rw [BitVec.add_assoc]
        exact congrArg BitVec.toNat (read ((h.tx.output i lt).field 16 8 (by decide)))
      have cap : readLE heap (TxRead.entry m (v.tx + 32) i + 24) 8 =
          readLE m (TxRead.entry m (v.tx + 32) i + 24) 8 :=
        read ((h.tx.output i lt).field 24 8 (by decide))
      rw [size, cap]
      exact h.single one lt
    most := h.most }

end BtcLean.Impl.ISA.Taproot

import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.Spend.BodyScripts
import BtcLean.Impl.ISA.TaprootGiven
import BtcLean.Impl.ISA.TaprootHashed

/-!
  # The spent output of the signed input for the BIP341 signature hash

  NewEngine asks the fetcher for the output that the signed input spends, and
  it stores the pointer in a table.

  Checked claims:
  * The output stays valid while its bytes stay the same.
  * A transaction, its cached hashes and this output are the arguments of the
    signature hash for every hash type.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The record at `at_` holds the output `out`. A message with its script has at most `most`
bytes. -/
structure SpentAt (P : Word → Prop) (m : Memory) (at_ : Word) (out : TxOut) (most : Nat) :
    Prop where
  /-- There is a record. -/
  some : at_ ≠ 0
  /-- It is aligned. -/
  lined : at_.toNat % 8 = 0
  /-- It lies in permitted memory. -/
  record : Span P at_ 32
  /-- So does the script. -/
  script : Span P (readLE m (at_ + 8) 8) (TxRead.count m (at_ + 8))
  /-- The script is not too long. -/
  short : 400 + TxRead.count m (at_ + 8) ≤ most
  /-- The capacity of the slice covers it and is legal. -/
  room : TxRead.count m (at_ + 8) ≤ (readLE m (at_ + 24) 8).toNat ∧
    (readLE m (at_ + 24) 8).toNat < 2 ^ 63
  /-- The record holds the output. -/
  held : TxRead.output m at_ = out

variable {P Q : Word → Prop} {m heap : Memory} {at_ : Word} {out : TxOut} {most : Nat}

/-- The output stays valid while its bytes do. -/
theorem SpentAt.kept (h : SpentAt P m at_ out most) (same : ∀ x, P x → Q x ∧ heap x = m x) :
    SpentAt Q heap at_ out most := by
  have byte : ∀ x, P x → heap x = m x := fun x mem => (same x mem).2
  have ptr : readLE heap (at_ + 8) 8 = readLE m (at_ + 8) 8 :=
    TxRead.Spans.keep byte (h.record.field 8 8 (by decide))
  have count : TxRead.count heap (at_ + 8) = TxRead.count m (at_ + 8) := by
    have := TxRead.Spans.keep byte (h.record.field 16 8 (by decide))
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat this
  refine ⟨h.some, h.lined, h.record.mono fun x mem => (same x mem).1, ?_, ?_, ?_, ?_⟩
  · rw [ptr, count]
    exact h.script.mono fun x mem => (same x mem).1
  · rw [count]
    exact h.short
  · rw [count, show readLE heap (at_ + 24) 8 = _ from
      TxRead.Spans.keep byte (h.record.field 24 8 (by decide))]
    exact h.room
  · exact (TxRead.output_kept byte h.record h.script).trans h.held

/-- The arguments of the signature hash for every hash type. -/
theorem given_all {p : Permissions} {I : Word → Prop} {tx hashes prevs count : Word} {i : Nat}
    {outs : List TxOut} (kind : UInt8)
    (spans : TxRead.Spans (fun x => p.readable x ∧ I x) m tx) (lined : TxRead.Aligned m tx)
    (sized : TxRead.Sized m tx) (inside : i < TxRead.count m (tx + 8))
    (spent : outs.length = TxRead.count m (tx + 8))
    (cached : Hashed (fun x => p.readable x ∧ I x) m hashes (TxRead.body m tx) outs)
    (table : i < count.toNat ∧ count.toNat < 2 ^ 63) (even : prevs.toNat % 8 = 0)
    (cell : Span (fun x => p.readable x ∧ I x) (prevs + word (8 * i)) 8)
    (entry : readLE m (prevs + word (8 * i)) 8 = at_)
    (prev : SpentAt (fun x => p.readable x ∧ I x) m at_ out most) (own : outs[i]? = some out) :
    Given p I m ⟨hashes, kind.toUInt32, tx, word i, prevs, count⟩ kind i outs most where
  tx := spans
  lined := lined
  index := ⟨rfl, inside⟩
  type := rfl
  spent := spent
  every _ := ⟨cached.some, cached.span, cached.prevouts, cached.amounts, cached.scripts,
    cached.sequences⟩
  outputs _ _ := ⟨cached.some, by
    simpa [BitVec.add_assoc] using cached.span.field 64 32 (by decide), cached.outputs⟩
  prev _ := by
    rw [slot, entry]
    refine ⟨table.1, table.2, ?_, cell, prev.some, prev.lined, prev.record, prev.script, prev.short,
      own.trans (congrArg some prev.held.symm), prev.room⟩
    change (prevs + word (8 * i)).toNat % 8 = 0
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  single _ lt := ⟨(sized.lock lt).trans_le (by decide), sized.full.lock i lt⟩
  most := (Nat.le_add_right _ _).trans prev.short

end BtcLean.Impl.ISA.Taproot

import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.ModelTx
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # The spent outputs in the example memory on RV64

  A signature under BIP341 covers all spent outputs. The caller of NewEngine passes
  their hashes and a fetcher. NewEngine asks the fetcher for the output that the
  checked input spends, and it stores the answer in a table.

  Checked claims:
  * The example memory holds the eight cached hashes, the fetcher and the record of the
    spent output.
  * With this output in the table, every memory with the same inputs holds the
    arguments of the signature hash, for every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (LeafBase)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count entry)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot

variable {c : Scene} {coin : TxOut} {m : Memory} {I : Word → Prop} {vm q : Word}
  {spend : SpendContext} {most k : Nat} {v : Taproot.Args} {kind : UInt8}

/-- The record of the spent output, which is also the state of the fetcher. -/
def Scene.record : Word := 0xe0000010008020

/-- A word of the fetcher or of the record behind it. -/
theorem coin_word (l : c.Fits) (few : k < 8) :
    readLE c.start (Scene.purse + word (8 * k)) 8 = c.coin k :=
  Spend.TxFixture.slotAt k few fun j hj _ =>
    witness_at l (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) j hj

/-- The output script of a scene. -/
theorem locking_text (l : c.Fits) (j : Nat) (lt : j < c.pk.length) :
    c.start (0x9000 + word j) = c.pk[j].toBitVec := by
  have few := l.pk
  have at_ : ((0x9000 : Word) + word j).toNat = 0x9000 + j := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, show (0x9000 : Word).toNat = 0x9000 from rfl]
    omega
  rw [start_plain l (by omega) (by unfold Spend.TxFixture.Slice; omega), Scene.plain,
    ite_eq_left (by omega)]
  exact Spend.SplitFixture.lockingWith (loader l).front j lt

/-- The record describes the spent output. -/
theorem record_output (l : c.Fits) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val) (same : ∀ x, given x → m x = c.start x) :
    readLE m (Scene.record + 8) 8 = 0x9000 ∧ count m (Scene.record + 8) = c.pk.length ∧
      Spend.TxRead.output m Scene.record = coin ∧
      c.pk.length ≤ (readLE m (Scene.record + 24) 8).toNat ∧
        (readLE m (Scene.record + 24) 8).toNat < 2 ^ 63 := by
  have few := l.pk
  have cell (k : Nat) (lt : k < 8) : readLE m (Scene.purse + word (8 * k)) 8 = c.coin k :=
    have at_ : (Scene.purse + word (8 * k)).toNat = 0xe0000010008000 + 8 * k := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
        show Scene.purse.toNat = 0xe0000010008000 from rfl]
      omega
    (Spend.TxRead.Spans.keep (P := given) same ((high_given (n := 8) (by omega)
      (by omega)).mono fun _ h => h.2)).trans (coin_word l lt)
  have amount : readLE m Scene.record 8 = coin.value.toBitVec :=
    (cell 4 (by decide)).trans (by simp [Scene.coin, Scene.value, paid])
  have ptr : readLE m (Scene.record + 8) 8 = 0x9000 := cell 5 (by decide)
  have len : readLE m (Scene.record + 8 + 8) 8 = word c.pk.length := cell 6 (by decide)
  have size : count m (Scene.record + 8) = c.pk.length := by
    rw [count, len, word, BitVec.toNat_ofNat]
    omega
  have cap : readLE m (Scene.record + 24) 8 = word c.pk.length := cell 7 (by decide)
  refine ⟨ptr, size, ?_, by
    rw [cap, word, BitVec.toNat_ofNat]
    omega⟩
  have lock : Spend.TxRead.slice m (Scene.record + 8) = c.pk :=
    Spend.TxRead.readSlice ptr len (by omega) fun j lt =>
      (same _ ((Low.held (a := 0x9000) (n := c.pk.length) (.inl ⟨by decide, by
        change 0x9000 + _ ≤ _; omega⟩)).2 j lt)).trans (locking_text l j lt)
  obtain ⟨value, ⟨⟨code, fits⟩⟩⟩ := coin
  obtain rfl : c.pk = code := pk
  unfold Spend.TxRead.output Spend.TxRead.script
  simp only [lock, amount]

/-- The arguments `v` of the signature hash. The transaction is at `v.tx`, and the entry `q`
of the table refers to the record. -/
theorem args_given (l : c.Fits) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val) (many : c.outs.length = c.body.inputs.val.length)
    (keep : ∀ x, given x → I x ∧ m x = c.start x)
    (tx : Spans (Seen permissions I) m v.tx) (lined : Aligned m v.tx) (sized : Sized m v.tx)
    (same : Spend.TxRead.body m v.tx = c.body) (place : v.index = word c.index)
    (type : v.hashType = kind.toUInt32) (hashes : v.hashes = Scene.cache)
    (table : c.index < v.count.toNat ∧ v.count.toNat < 2 ^ 63)
    (at_ : Taproot.slot v c.index = q) (even : q.toNat % 8 = 0)
    (cell : Span (Seen permissions I) q 8) (found : readLE m q 8 = Scene.record)
    (short : 520 ≤ most ∧ 400 + c.pk.length ≤ most) :
    Taproot.Given permissions I m v kind c.index c.outs most := by
  have few := l.pk
  have more {a : Word} {n : Nat} (h : Span (Seen permissions given) a n) :
      Span (Seen permissions I) a n := h.mono fun x own => ⟨own.1, (keep x own.2).1⟩
  have ins : count m (v.tx + 8) = c.body.inputs.val.length := by
    have := congrArg (fun t => t.inputs.val.length) same
    simpa only [Spend.TxRead.body, Spend.TxRead.table_length] using this
  have valid := (List.getElem?_eq_some_iff.mp l.selected).choose
  have sum (k : Nat) (lt : k < c.digests.length) :
      ShaReply.argument m (Scene.cache + word (32 * k)) 32 = c.digests[k] := by
    refine Eq.trans ?_ (sum_at l k lt)
    have few : k < 8 := lt
    have held : Span (Seen permissions given) (Scene.cache + word (32 * k)) 32 := by
      have at_ : (Scene.cache + word (32 * k)).toNat = 0xe0000010000000 + 32 * k := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
          show Scene.cache.toNat = 0xe0000010000000 from rfl]
        omega
      exact high_given (by omega) (by omega)
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (keep _ (held.2 j j.isLt).2).2
  obtain ⟨ptr, size, record, room⟩ := record_output l paid pk fun x h => (keep x h).2
  exact {
    tx := tx
    lined := lined
    index := ⟨place, ins ▸ valid⟩
    type := by rw [type]; simp
    spent := many.trans ins.symm
    every := fun _ => by
      rw [hashes, same]
      exact ⟨by decide, more (high_given (by decide) (by decide)), sum 3 (show 3 < 8 by decide),
        sum 7 (show 7 < 8 by decide), sum 6 (show 6 < 8 by decide), sum 4 (show 4 < 8 by decide)⟩
    outputs := fun _ _ => by
      rw [hashes, same]
      exact ⟨by decide, more (high_given (by decide) (by decide)), sum 5 (show 5 < 8 by decide)⟩
    prev := fun _ => by
      rw [at_, found, ptr, size, record]
      refine ⟨table.1, table.2, even, cell, by decide, by decide,
        more (high_given (by decide) (by decide)), ?_, short.2, paid, room⟩
      exact more ((Low.held (a := 0x9000) (.inl ⟨by decide, by
        change 0x9000 + _ ≤ _; omega⟩)).mono fun _ h => ⟨given_readable h, h⟩)
    single := fun _ lt => by
      refine ⟨?_, sized.full.lock _ lt⟩
      have active : c.index < (Spend.TxRead.body m v.tx).outputs.val.length :=
        lt.trans_eq (Spend.TxRead.table_length ..).symm
      have lock := Spend.SerializerSize.lock active
      rw [show (Spend.TxRead.body m v.tx).outputs.val[c.index] = _ from
        Spend.TxRead.table_get active] at lock
      have width : (Spend.TxRead.output m
          (entry m (v.tx + 32) c.index)).scriptPubKey.code.val.length =
            count m (entry m (v.tx + 32) c.index + 8) := List.length_ofFn
      have := sized.short
      omega
    most := (by decide : 400 ≤ 520).trans short.1 }

/-- The arguments of the signature hash. The engine is at `vm`, and the entry `q` of the
table that starts at the address `readLE m (vm + 104) 8` refers to the record. -/
theorem leaf_base (l : c.Fits) (paid : c.outs[c.index]? = some coin)
    (pk : c.pk = coin.scriptPubKey.code.val)
    (outs : spend.spentOutputs = c.outs) (many : c.outs.length = c.body.inputs.val.length)
    (body : spend.tx.body = c.body) (index : spend.index = c.index)
    (keep : ∀ x, given x → I x ∧ m x = c.start x)
    (tx : Spans (Seen permissions I) m (vm + 8)) (lined : Aligned m (vm + 8))
    (sized : Sized m (vm + 8)) (same : Spend.TxRead.body m (vm + 8) = c.body)
    (fields : Span (Seen permissions I) (vm + 72) 56)
    (place : readLE m (vm + 72) 8 = word c.index) (hashes : readLE m (vm + 96) 8 = Scene.cache)
    (table : c.index < (readLE m (vm + 112) 8).toNat ∧ (readLE m (vm + 112) 8).toNat < 2 ^ 63)
    (at_ : readLE m (vm + 104) 8 + word (8 * c.index) = q) (even : q.toNat % 8 = 0)
    (cell : Span (Seen permissions I) q 8) (found : readLE m q 8 = Scene.record)
    (short : 520 ≤ most ∧ 400 + c.pk.length ≤ most) :
    LeafBase permissions I m vm spend most where
  fields := fields
  body := body.trans same.symm
  most := short.1
  hash kind := by
    rw [index, outs]
    exact args_given (v := Taproot.engineArgs m vm kind) l paid pk many keep tx lined sized same
      place rfl hashes table at_ even cell found short

end BtcLean.Impl.ISA.RV64.Model

import BtcLean.Impl.ISA.RV64.ModelTx
import BtcLean.Impl.ISA.SpentRows

/-!
  # The fetcher for all spent outputs in the example memory on RV64

  A caller that passes no cached signature hashes gives NewEngine a fetcher that
  finds every spent output. In the example the state of this fetcher is a pointer
  to the transaction, followed by one record for each spent output.

  Checked claims:
  * The method table names the method of the fetcher.
  * The state of the fetcher refers to the transaction.
  * The records hold the spent outputs with their scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SigHashes (OutputAt)
open BtcLean.Impl.ISA.Spend.TxFixture (scriptPtr)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {most k : Nat}

/-- The state of the fetcher. -/
def Scene.finder : Word := Scene.ledger + 32

/-- A word of the method table or of the state of the fetcher. -/
theorem ledger_word (l : c.Fits) (few : k < 5 + 4 * c.known.length) :
    readLE c.start (Scene.ledger + word (8 * k)) 8 = c.book k :=
  Spend.TxFixture.slotAt k few fun j hj _ =>
    witness_at l
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) j hj

/-- The method table names the method. -/
theorem ledger_method (l : c.Fits) :
    readLE c.start (Scene.ledger + 24) 8 = Runtime.searchBase :=
  ledger_word l (k := 3) (by omega)

/-- The state of the fetcher starts with the pointer to the transaction. -/
theorem ledger_tx (l : c.Fits) : readLE c.start Scene.finder 8 = 0x2000 :=
  ledger_word l (k := 4) (by omega)

/-- A part of the pool of scripts. -/
private theorem part_le {xs : List (List UInt8)} (lt : k < xs.length) :
    (xs.take k).flatten.length + xs[k].length ≤ xs.flatten.length := by
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [List.flatten_append, List.drop_eq_getElem_cons lt, List.flatten_cons]
  simp only [List.length_append]
  omega

/-- A record holds its spent output. -/
theorem ledger_output (l : c.Fits) (all : c.known = c.outs) (lt : k < c.outs.length)
    (large : 400 + 2 ^ 29 ≤ most) :
    OutputAt (Seen permissions given) c.start (Scene.finder + 8 + word (32 * k)) c.outs[k]
      most := by
  obtain ⟨many, long⟩ := c.known_small
  rw [all] at many long
  have here : k < (Scene.locks c.outs).length := by rwa [Scene.locks, List.length_map]
  have part := part_le here
  have lock : (Scene.locks c.outs)[k] = c.outs[k].scriptPubKey.code.val := by
    simp [Scene.locks]
  rw [lock] at part
  have cell (o : Nat) (few : o < 4) :
      readLE c.start (Scene.finder + 8 + word (32 * k) + word (8 * o)) 8 =
        if o = 0 then c.outs[k].value.toBitVec else
          Scene.header (scriptPtr Scene.scripts (Scene.locks c.outs) k)
            c.outs[k].scriptPubKey.code.val.length (o - 1) := by
    have at_ : Scene.finder + 8 + word (32 * k) + word (8 * o) =
        Scene.ledger + word (8 * (5 + 4 * k + o)) := by
      unfold Scene.finder
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, word, word, word,
        ← BitVec.ofNat_add, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        show (32 : Word) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [at_, ledger_word l (by rw [all]; omega), Scene.book, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), all,
      show (5 + 4 * k + o - 5) / 4 = k by omega, show (5 + 4 * k + o - 5) % 4 = o by omega]
    simp only [List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem here, lock]
  have amount : readLE c.start (Scene.finder + 8 + word (32 * k)) 8 =
      c.outs[k].value.toBitVec :=
    (congrArg (readLE c.start · 8) (BitVec.add_zero _).symm).trans (cell 0 (by decide))
  have ptr : readLE c.start (Scene.finder + 8 + word (32 * k) + 8) 8 =
      scriptPtr Scene.scripts (Scene.locks c.outs) k := cell 1 (by decide)
  have len : readLE c.start (Scene.finder + 8 + word (32 * k) + 8 + 8) 8 =
      word c.outs[k].scriptPubKey.code.val.length := by
    rw [BitVec.add_assoc _ 8 8]
    exact cell 2 (by decide)
  have cap : readLE c.start (Scene.finder + 8 + word (32 * k) + 24) 8 =
      word c.outs[k].scriptPubKey.code.val.length := cell 3 (by decide)
  have size : count c.start (Scene.finder + 8 + word (32 * k) + 8) =
      c.outs[k].scriptPubKey.code.val.length := by
    rw [count, len, word, BitVec.toNat_ofNat]
    omega
  have place : (Scene.finder + 8 + word (32 * k)).toNat = 0xf0000000000028 + 32 * k := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show (Scene.finder + 8).toNat = 0xf0000000000028 from rfl]
    omega
  have text : (scriptPtr Scene.scripts (Scene.locks c.outs) k).toNat =
      0xf0000001000000 + ((Scene.locks c.outs).take k).flatten.length := by
    rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show Scene.scripts.toNat = 0xf0000001000000 from rfl]
    omega
  have room : count c.start (Scene.finder + 8 + word (32 * k) + 8) ≤
      (readLE c.start (Scene.finder + 8 + word (32 * k) + 24) 8).toNat ∧
        (readLE c.start (Scene.finder + 8 + word (32 * k) + 24) 8).toNat < 2 ^ 63 := by
    rw [size, cap, word, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨fun zero => ?_, by omega, high_given (by omega) (by omega), ?_, by omega,
    room, ?_⟩, room⟩
  · rw [zero] at place
    exact absurd place (by rw [show (0 : Word).toNat = 0 from rfl]; omega)
  · rw [ptr, size]
    exact high_given (by omega) (by omega)
  · have script : Spend.TxRead.slice c.start (Scene.finder + 8 + word (32 * k) + 8) =
        c.outs[k].scriptPubKey.code.val :=
      Spend.TxRead.readSlice ptr len (by omega) fun j hj => by
        have one := Spend.TxFixture.poolAt (witness_at l (seg := .image Scene.scripts _)
          (by simp [Scene.witness, all, Spend.TxFixture.pool])) k here j (by rwa [lock])
        rw [one]
        simp only [lock]
    generalize c.outs[k] = out at amount script
    obtain ⟨value, ⟨⟨code, fits⟩⟩⟩ := out
    unfold Spend.TxRead.output Spend.TxRead.script
    simp only [script, amount]

end BtcLean.Impl.ISA.RV64.Model

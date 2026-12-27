import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.LeafModelReady

/-!
  # What a signature check of the leaf script reads in the RV64 example

  Checked claims:
  * The record of the script path has the annex and the leaf hash of the spend.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Spend.TxFixture (scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {P : Path} {spend : SpendContext} {k most : Nat}

/-- An item of the witness has an address above the stack. -/
private theorem item_high (l : P.Fits) :
    0xe0000010010000 ≤ (scriptPtr Scene.store P.items k).toNat := by
  have size := l.scene.size
  rw [l.items] at size
  have part : (P.items.take k).flatten.length ≤ P.items.flatten.length := by
    conv => rhs; rw [← List.take_append_drop k P.items]
    rw [List.flatten_append, List.length_append]
    omega
  rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    show Scene.store.toNat = 0xe0000010010000 from rfl]
  omega

/-- The slice of the annex in the record of the script path. -/
private theorem annex_slice (l : P.Fits) {a : List UInt8} (here : P.annex = some a) :
    readLE P.memory Path.tap 8 ≠ 0 ∧
      SliceAt (Seen permissions leafGranted) P.memory Path.tap a := by
  have many := items_length (P := P)
  rw [here] at many
  change P.items.length = P.args.length + 2 + 1 at many
  have cell (o : Nat) (few : o < 3) : readLE P.memory (Path.tap + word (8 * o)) 8 =
      Scene.header (scriptPtr Scene.store P.items (P.args.length + 2)) a.length o := by
    refine (leaf_slot l (.tail _ (.tail _ (.tail _ (.head _)))) few).trans ?_
    rw [Path.last, here]
    rfl
  have ptr : readLE P.memory Path.tap 8 =
      scriptPtr Scene.store P.items (P.args.length + 2) :=
    (congrArg (readLE _ · 8) (BitVec.add_zero _).symm).trans (cell 0 (by decide))
  have item := item_loose l (k := P.args.length + 2) (by omega)
  have get : P.items.getD (P.args.length + 2) [] = a := by
    simp [Path.items, here, List.getD_eq_getElem?_getD]
  rw [Scene.item, l.items, get] at item
  obtain ⟨span, bytes, -, short⟩ := item
  dsimp only at span bytes short
  refine ⟨?_, cell 1 (by decide), ?_, by rw [ptr]; exact span, ?_⟩
  · have high := item_high l (k := P.args.length + 2)
    rw [ptr]
    intro zero
    rw [zero] at high
    exact absurd high (by decide)
  · rw [show readLE P.memory (Path.tap + 16) 8 = word a.length from cell 2 (by decide), word,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨le_rfl, short⟩
  rw [ptr]
  exact ShaReply.reads rfl (by omega) bytes

/-- The record of the script path and the engine hold all that a signature check
reads. -/
theorem leaf_given (l : P.Fits)
    (base : LeafBase permissions leafGranted P.memory (spot 0) spend most)
    (short : ∀ a ∈ P.annex, a.length + 9 ≤ most) :
    LeafGiven permissions leafGranted P.memory (spot 0) Path.tap spend P.annex P.leaf most where
  fields := base.fields
  body := base.body
  hash := base.hash
  fits := by decide
  slice := by
    have at_ : Path.tap.toNat = 0x400bdf8 := by decide
    exact leaf_reach (by decide) fun x lo hi => .inr (.inr (by omega))
  plain none := by
    refine (congrArg (readLE _ · 8) (BitVec.add_zero _).symm).trans
      ((leaf_slot l (.tail _ (.tail _ (.tail _ (.head _)))) (k := 0) (by decide)).trans ?_)
    rw [Path.last, none]
    rfl
  annex a here := by
    obtain ⟨full, slice⟩ := annex_slice l here
    refine ⟨full, slice, ?_⟩
    have := short a here
    have := CompactSize.encode_length_le (UInt64.ofNat a.length)
    rw [Script.Sighash.serializeScriptCode, List.length_append]
    omega
  place := by
    have at_ : (Path.tap + 28).toNat = 0x400be14 := by decide
    exact leaf_reach (by decide) fun x lo hi => .inr (.inr (by omega))
  leaf := by
    have size : P.leaf.bytes.length = 32 := P.leaf.2
    refine ShaReply.reads (by rw [size]; rfl) (by omega) fun j lt => ?_
    refine (leaf_byte l (seg := .image (Path.tap + 28) (P.leaf.bytes.map UInt8.toBitVec).toArray)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (j := j) (by
        change j < (P.leaf.bytes.map UInt8.toBitVec).toArray.size
        rwa [List.size_toArray, List.length_map])).trans ?_
    change (P.leaf.bytes.map UInt8.toBitVec).toArray[j]! = _
    rw [getElem!_pos _ _ (by rwa [List.size_toArray, List.length_map])]
    simp
  most := base.most

end BtcLean.Impl.ISA.RV64.Model

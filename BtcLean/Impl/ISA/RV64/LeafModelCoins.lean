import BtcLean.Impl.ISA.RV64.LeafModelFrame
import BtcLean.Impl.ISA.RV64.ModelGiven

/-!
  # The transaction and the spent output in the RV64 script path example

  Checked claims:
  * The engine holds the header of the transaction and refers to its tables.
  * The table of spent outputs has the record of the checked output.
  * So the memory holds the arguments of the BIP341 signature hash for the leaf script.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (LeafBase)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned SameHeader Sized Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {P : Path} {spend : SpendContext}

/-- The scene as inputs of the loop. -/
theorem given_leaf {x : Word} (l : P.Fits) (h : given x) :
    leafGranted x ∧ P.memory x = P.scene.start x := ⟨.inl h, leaf_same l h⟩

/-- The engine holds the header of the transaction. -/
theorem leaf_header (l : P.Fits) : SameHeader P.memory 0x2000 (spot 0 + 8) := fun k => by
  have lt := k.isLt
  have one := (transaction l.scene).1.header.field (8 * k.val) 8 (by omega)
  refine Eq.trans ?_ (Spend.TxRead.Spans.keep (fun _ h => leaf_same l h) one).symm
  rw [show spot 0 + 8 + BitVec.ofNat 64 (8 * k.val) = spot 0 + word (8 * (k.val + 1)) by
    rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      Nat.mul_succ, Nat.add_comm 8], leaf_word l (by omega), Path.word,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

/-- The transaction in the engine. -/
theorem leaf_transaction (l : P.Fits) :
    Spans (Seen permissions leafGranted) P.memory (spot 0 + 8) ∧
      Aligned P.memory (spot 0 + 8) ∧ Sized P.memory (spot 0 + 8) ∧
        Spend.TxRead.body P.memory (spot 0 + 8) = P.scene.body := by
  have same (x : Word) (h : given x) : P.memory x = P.scene.start x := leaf_same l h
  obtain ⟨spans, lined, sized, body, -⟩ := transaction l.scene
  have moved := leaf_header l
  refine ⟨moved.spans (Legacy.spans_mono (fun _ h => ⟨given_readable h, .inl h⟩)
      (spans.kept same)) (leaf_reach (by decide) fun x lo hi => ?_),
    moved.aligned (Legacy.aligned_after same spans lined) (by decide),
    moved.sized (sized.kept same spans), moved.body.trans ((spans.body same).trans body)⟩
  have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
  unfold leafGranted
  omega

/-- The spend that a signature check of the leaf script is about. -/
structure Path.Spends (P : Path) (spend : SpendContext) : Prop where
  /-- The transaction. -/
  body : spend.tx.body = P.scene.body
  /-- The index of the input. -/
  index : spend.index = P.scene.index
  /-- The outputs that the inputs spend. -/
  outs : spend.spentOutputs = P.scene.outs
  /-- There is one for each input. -/
  many : P.scene.outs.length = P.scene.body.inputs.val.length
  /-- The scene has the script of the checked output. -/
  paid : ∃ coin, P.scene.outs[P.scene.index]? = some coin ∧
    P.scene.pk = coin.scriptPubKey.code.val

/-- The memory holds the arguments of the signature hash, for every hash type. -/
theorem leaf_based (l : P.Fits) (s : P.Spends spend) :
    LeafBase permissions leafGranted P.memory (spot 0) spend 20000 := by
  obtain ⟨coin, paid, pk⟩ := s.paid
  obtain ⟨spans, lined, sized, body⟩ := leaf_transaction l
  have valid := (List.getElem?_eq_some_iff.mp l.scene.selected).choose
  have few := l.scene.bounds.inputs
  have size := l.scene.pk
  have at_ : (Path.table + word (8 * P.scene.index)).toNat =
      0x72000000000000 + 8 * P.scene.index := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      show Path.table.toNat = 0x72000000000000 from rfl]
    omega
  have count : (readLE P.memory (spot 0 + 112) 8).toNat = P.scene.body.inputs.val.length := by
    rw [show readLE P.memory (spot 0 + 112) 8 = _ from leaf_word l (k := 14) (by decide)]
    change (word _).toNat = _
    rw [word, BitVec.toNat_ofNat]
    omega
  have cell : readLE P.memory (Path.table + word (8 * P.scene.index)) 8 = Scene.record :=
    (leaf_slot l (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _))))))))) valid).trans (ite_eq_left rfl)
  refine leaf_base (q := Path.table + word (8 * P.scene.index)) l.scene paid pk s.outs s.many
    s.body s.index (fun x h => given_leaf l h) spans lined sized body
    (leaf_reach (by decide) fun x lo hi => ?_)
    (leaf_word l (k := 9) (by decide)) (leaf_word l (k := 12) (by decide)) (by omega)
    (congrArg (· + _) (leaf_word l (k := 13) (by decide))) (by omega)
    (leaf_reach (by omega) fun x lo hi => .inr (.inl (by omega))) cell (by omega)
  have start : (spot 0 + 72).toNat = 0x4000048 := by decide
  unfold leafGranted
  omega

/-- The engine has no signature cache. -/
theorem leaf_nocache (l : P.Fits) : readLE P.memory (spot 0 + 88) 8 = 0 :=
  leaf_word l (k := 11) (by decide)

end BtcLean.Impl.ISA.RV64.Model

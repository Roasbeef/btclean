import BtcLean.Impl.ISA.RV64.Chain.Model.Boxed
import BtcLean.Impl.ISA.X86.Chain.Go.BlockAt
import BtcLean.Impl.ISA.X86.Chain.Model.Near

/-!
  # Blocks with canonical addresses

  Checked claims:
  * `near_rows`, `near_tx`, `near_box` and `near_boxes`: the program for x86-64 can read
    the transactions that the program for RV64 can read, if all inputs have canonical
    addresses.
  * `holds_block`: the bytes of a block are a block for this machine.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds blockBytes sliceBytes_length le_length)
open BtcLean.Impl.ISA.RV64.Go (BoxAt Given InputAt ItemAt OutputAt Pointers Rows TxAt)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

variable {serve : Word → State → State} {other : Word → Btcd.RiscV.State → Btcd.RiscV.State}
  {S : Given} {a : Word} {stride : Nat} {α : Type} {P Q : Word → α → Prop} {xs : List α}
  {tx : Tx} {txs : List Tx}

/-- The elements of an array can be read. -/
theorem near_rows (near : Near S) (h : Rows (RV64.Chain.Model.program other) S stride P a xs)
    (each : ∀ a x, P a x → Q a x) : Rows (program serve).base S stride Q a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨near_shown near h.2.1 h.1, h.2.1, each a x h.2.2.1, ih h.2.2.2⟩

private theorem near_item {bytes : List UInt8} (near : Near S)
    (h : ItemAt (RV64.Chain.Model.program other) S a bytes) :
    ItemAt (program serve).base S a bytes := ⟨h.1, near_text near h.2⟩

private theorem near_input {i : SegwitInput} (near : Near S)
    (h : InputAt (RV64.Chain.Model.program other) S a i) :
    InputAt (program serve).base S a i where
  shown := near_shown near h.own h.shown
  own := h.own
  hash := near_text near h.hash
  index := h.index
  script := near_item near h.script
  witness := h.witness
  items := near_rows near h.items fun _ _ => near_item near
  sequence := h.sequence

private theorem near_output {o : TxOut} (near : Near S)
    (h : OutputAt (RV64.Chain.Model.program other) S a o) :
    OutputAt (program serve).base S a o where
  shown := near_shown near h.own h.shown
  own := h.own
  value := h.value
  script := near_item near h.script

/-- A transaction can be read. -/
theorem near_tx (near : Near S) (h : TxAt (RV64.Chain.Model.program other) S a tx) :
    TxAt (program serve).base S a tx where
  shown := near_shown near h.own h.shown
  own := h.own
  version := h.version
  ins := h.ins
  inputs := near_rows near h.inputs fun _ _ => near_input near
  outs := h.outs
  outputs := near_rows near h.outputs fun _ _ => near_output near
  lockTime := h.lockTime

/-- A structure btcutil.Tx can be read. Its caches are not inputs. -/
theorem near_box (near : ∀ x, S.I x → x.toNat < 0x20000000)
    (h : BoxAt (RV64.Chain.Model.program other) S a tx) : BoxAt (program serve).base S a tx := by
  have wide : Near S := fun x own => (near x own).trans (by decide)
  have first := near a (h.own a (by change (a - a).toNat < 8; simp))
  have low {k : Nat} (few : k ≤ 64) {b : Word} (part : Part (b, k) (a, 64)) : Low (b, k) :=
    fun x hit => by
      have hit : (x - a).toNat < 64 := part x hit
      change x.toNat < 2 ^ 47
      bv_omega
  refine ⟨(low (by decide) .refl).shown h.shown, (low (by decide) (by region)).owned h.cells, h.own,
    h.own', near_tx wide h.msg, h.raw.imp id fun ⟨cap, raw⟩ => ⟨cap, { raw with
      text := near_text wide raw.text }⟩⟩

/-- The transactions of a block can be read. -/
theorem near_boxes (near : ∀ x, S.I x → x.toNat < 0x20000000)
    (h : Pointers (RV64.Chain.Model.program other) S
      (BoxAt (RV64.Chain.Model.program other) S) a txs) :
    Pointers (program serve).base S (BoxAt (program serve).base S) a txs :=
  near_rows (fun x own => (near x own).trans (by decide)) h fun _ _ => near_box near

/-- The bytes of a block are a block for this machine. Its time zone is UTC. -/
theorem holds_block {a : Nat} {b : BtcLean.Block} (h : Holds S a (blockBytes a b))
    (even : a % 8 = 0) (near : Near S) : BlockAt (program serve) S (BitVec.ofNat 64 a) b := by
  have old := h.block (serve := fun _ t => t) b even
  have zone := h.right.right.right.right.right.right.left
  simp only [List.length_map, b.header.prevBlockHash.length_val, b.header.merkleRoot.length_val,
    le_length, Nat.add_assoc, Nat.reduceAdd] at zone
  have zone := zone.number (by decide) (by decide)
  rw [BitVec.ofNat_add] at zone
  have head := old.header
  exact {
    shown := near_shown near old.own old.shown
    own := old.own
    header := {
      shown := near_shown near head.own head.shown
      own := head.own
      version := head.version
      previous := near_text near head.previous
      root := near_text near head.root
      nanos := head.nanos
      time := head.time
      zone := .inl zone
      bits := head.bits
      nonce := head.nonce }
    count := old.count
    txs := near_rows near old.txs fun _ _ => near_tx near }

end BtcLean.Impl.ISA.X86.Chain.Model

import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs

/-!
  # More inputs keep a block

  A part of a run can have more inputs than the whole run. The block and its
  transactions are still inputs in this part.

  Checked claims:
  * `Extends.rows`: an array stays one if its elements stay.
  * `Extends.slice`, `Extends.item`, `Extends.raw`: slices.
  * `Extends.tx`, `Extends.block`: a transaction and a block.
  * `Extends.box`, `Extends.listed`: the structures btcutil.Tx and btcutil.Block.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules

variable {α : Type} {G : Program} {S S' : Given} {a : Word} {n cap stride : Nat}
  {bytes : List UInt8}

/-- More inputs come in two steps. -/
theorem Extends.trans {S'' : Given} (e : Extends S S') (f : Extends S' S'') : Extends S S'' :=
  ⟨fun x own => f.sub x (e.sub x own), fun x own => (f.same x (e.sub x own)).trans (e.same x own)⟩

/-- The pointer of a slice. -/
theorem Extends.data (e : Extends S S') (own : Within S.I (a, 8)) : S'.data a = S.data a :=
  e.read own

/-- An array. -/
theorem Extends.rows {P Q : Word → α → Prop} (e : Extends S S')
    (each : ∀ a x, Within S.I (a, stride) → P a x → Q a x) {xs : List α}
    (h : Rows G S stride P a xs) : Rows G S' stride Q a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := h
    exact ⟨shown, e.within own, each a x own one, ih rest⟩

/-- An array of pointers. -/
theorem Extends.pointers {P Q : Word → α → Prop} (e : Extends S S')
    (each : ∀ a x, P a x → Q a x) {xs : List α} (h : Pointers G S P a xs) :
    Pointers G S' Q a xs :=
  e.rows (fun a x own one => by rw [e.data own]; exact each _ x one) h

/-- The length and the capacity of a slice. -/
theorem Extends.slice (e : Extends S S') (own : Within S.I (a, 24)) (h : Slice S a n) :
    Slice S' a n where
  len := (e.read (own.part (by region))).trans h.len
  small := h.small
  room := by
    rw [e.read (own.part (by region))]
    exact h.room

/-- A slice of bytes. -/
theorem Extends.item (e : Extends S S') (own : Within S.I (a, 24)) (h : ItemAt G S a bytes) :
    ItemAt G S' a bytes :=
  ⟨e.slice own h.1, by rw [e.data (own.part (by region))]; exact e.text h.2⟩

/-- A slice of bytes that is not nil. -/
theorem Extends.raw (e : Extends S S') (own : Within S.I (a, 24)) (h : RawAt G S a bytes cap) :
    RawAt G S' a bytes cap where
  text := by rw [e.read (own.part (by region))]; exact e.text h.text
  some := by rw [e.read (own.part (by region))]; exact h.some
  len := (e.read (own.part (by region))).trans h.len
  space := (e.read (own.part (by region))).trans h.space
  fit := h.fit
  small := h.small

/-- An input of a transaction. -/
theorem Extends.input {i : SegwitInput} (e : Extends S S') (h : InputAt G S a i) :
    InputAt G S' a i := by
  have own := h.own
  exact {
    shown := h.shown
    own := e.within own
    hash := e.text h.hash
    index := (e.read (own.part (by region))).trans h.index
    script := e.item (own.part (by region)) h.script
    witness := e.slice (own.part (by region)) h.witness
    items := by
      rw [e.data (own.part (by region))]
      exact e.rows (fun _ _ own one => e.item own one) h.items
    sequence := (e.read (own.part (by region))).trans h.sequence }

/-- An output of a transaction. -/
theorem Extends.output {o : TxOut} (e : Extends S S') (h : OutputAt G S a o) :
    OutputAt G S' a o where
  shown := h.shown
  own := e.within h.own
  value := (e.read (h.own.part (by region))).trans h.value
  script := e.item (h.own.part (by region)) h.script

/-- A transaction. -/
theorem Extends.tx {tx : Tx} (e : Extends S S') (h : TxAt G S a tx) : TxAt G S' a tx := by
  have own := h.own
  exact {
    shown := h.shown
    own := e.within own
    version := (e.read (own.part (by region))).trans h.version
    ins := e.slice (own.part (by region)) h.ins
    inputs := by
      rw [e.data (own.part (by region))]
      exact e.pointers (fun _ _ => e.input) h.inputs
    outs := e.slice (own.part (by region)) h.outs
    outputs := by
      rw [e.data (own.part (by region))]
      exact e.pointers (fun _ _ => e.output) h.outputs
    lockTime := (e.read (own.part (by region))).trans h.lockTime }

/-- A block. -/
theorem Extends.block {b : BtcLean.Block} (e : Extends S S') (h : BlockAt G S a b) :
    BlockAt G S' a b := by
  have own := h.own
  exact {
    shown := h.shown
    own := e.within own
    header := e.header h.header
    count := e.slice (own.part (by region)) h.count
    txs := by
      rw [e.data (own.part (by region))]
      exact e.pointers (fun _ _ => e.tx) h.txs }

/-- A structure btcutil.Tx. -/
theorem Extends.box {tx : Tx} (e : Extends S S') (h : BoxAt G S a tx) : BoxAt G S' a tx where
  shown := h.shown
  cells := h.cells
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.read h.own]
    exact e.tx h.msg
  raw := by
    have first : readLE S'.start (a + 40#64) 8 = readLE S.start (a + 40#64) 8 :=
      e.read (h.own'.part (by region))
    have second : readLE S'.start (a + 48#64) 8 = readLE S.start (a + 48#64) 8 :=
      e.read (h.own'.part (by region))
    rw [first, second]
    exact h.raw.imp (fun h => h) fun ⟨cap, raw⟩ => ⟨cap, e.raw (h.own'.part (by region)) raw⟩

/-- A structure btcutil.Block with its list. -/
theorem Extends.listed {b : BtcLean.Block} (e : Extends S S') (h : BlockBoxAt G S a b) :
    BlockBoxAt G S' a b where
  shown := h.shown
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.data h.own]
    exact e.block h.msg
  count := e.slice (h.own'.part (by region)) h.count
  txs := by
    rw [e.data (h.own'.part (by region))]
    exact e.pointers (fun _ _ => e.box) h.txs
  complete := (e.read (h.own'.part (by region))).trans h.complete

end BtcLean.Impl.ISA.RV64.Go

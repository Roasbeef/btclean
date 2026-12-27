import BtcLean.Impl.ISA.RV64.Parse.Shut

/-!
  # RowLayout predicates with fewer writable bytes

  Checked claims:
  * Every layout predicate of a transaction holds with fewer writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

variable {p q : Permissions} {m : Memory} {a : Word} {r : Word × Nat} {al step : Nat}
  {text : List UInt8}

/-- Ranges. -/
theorem Tighter.given (t : Tighter p q) (h : Given p al r) : Given q al r :=
  ⟨t.read ▸ h.shown, fun x hit own => h.fixed x hit (t.write x own)⟩

/-- Bytes. -/
theorem Tighter.bytes (t : Tighter p q) (h : BytesAt p a text m) : BytesAt q a text m :=
  ⟨t.given h.given, h.room, h.same⟩

/-- Scripts. -/
theorem Tighter.script (t : Tighter p q) (h : ScriptAt p a text m) : ScriptAt q a text m := by
  obtain ⟨object, small, data, stored, text⟩ := h
  exact ⟨t.given object, small, data, stored, t.bytes text⟩

/-- Items. -/
theorem Tighter.item (t : Tighter p q) (h : ItemAt p a text m) : ItemAt q a text m := by
  obtain ⟨header, b, first, last, text⟩ := h
  exact ⟨t.given header, b, first, last, t.bytes text⟩

/-- Rows of records. -/
theorem Tighter.rows {α : Type} {row row' : Word → α → Memory → Prop} {xs : List α}
    (each : ∀ a x, row a x m → row' a x m) (h : Rows p row step a xs m) :
    Rows q row' step a xs m := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨each _ _ h.1, ih h.2⟩

/-- Vectors. -/
theorem Tighter.vector {α : Type} {row row' : Word → α → Memory → Prop} {xs : List α}
    (t : Tighter p q) (each : ∀ a x, row a x m → row' a x m) (h : VectorAt p row step a xs m) :
    VectorAt q row' step a xs m := by
  obtain ⟨header, b, first, last, room, rows⟩ := h
  exact ⟨t.given header, b, first, last, room, Tighter.rows (p := p) each rows⟩

/-- Witness stacks. -/
theorem Tighter.stack {xs : List (List UInt8)} (t : Tighter p q) (h : StackAt p a xs m) :
    StackAt q a xs m := t.vector (fun _ _ => t.item) h

/-- Inputs. -/
theorem Tighter.input {x : TxIn} (t : Tighter p q) (h : InputAt p a x m) : InputAt q a x m :=
  ⟨t.given h.record, h.txid, h.vout, t.script h.script, h.sequence⟩

/-- Outputs. -/
theorem Tighter.output {x : TxOut} (t : Tighter p q) (h : OutputAt p a x m) : OutputAt q a x m :=
  ⟨t.given h.record, h.value, t.script h.script⟩

/-- Transactions. -/
theorem Tighter.tx {tx : Tx} (t : Tighter p q) (h : TxAt p a tx m) : TxAt q a tx m :=
  { h with
    object := t.given h.object
    inputs := t.vector (fun _ _ => t.input) h.inputs
    witness := Tighter.rows (p := p) (fun _ _ => t.stack) h.witness
    outputs := t.vector (fun _ _ => t.output) h.outputs }

/-- Shared pointers to transactions. -/
theorem Tighter.txRef {tx : Tx} (t : Tighter p q) (h : TxRefAt p a tx m) : TxRefAt q a tx m := by
  obtain ⟨record, b, ptr, tx⟩ := h
  exact ⟨t.given record, b, ptr, t.tx tx⟩

end BtcLean.Impl.ISA.RV64.Parse

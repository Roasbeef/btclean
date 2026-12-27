import BtcLean.Impl.ISA.RV64.Decode.Inputs
import BtcLean.Impl.ISA.RV64.Decode.Outputs
import BtcLean.Impl.ISA.RV64.Decode.Stacks

/-!
  # A transaction behind its witnesses

  Checked claims:

  * `InputsRead.outside`: the witnesses do not change the other parts of the inputs.
  * `OutputsRead.same`: stores to other places keep the outputs.
  * `StacksRead.blank`: fresh inputs have empty witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

/-- The parts of a transaction before its scripts get their own memory. The array of the
inputs is at `A` and the array of their addresses at `P`. The array of the outputs is at `B`
and the array of their addresses at `O`. -/
structure TxRead (G : Program) (r : Nat → Word) (A P B O : Word) (ins : List TxIn)
    (wits : List WitnessStack) (outs : List TxOut) (ps qs D : Nat → Word)
    (Q : Nat → Nat → Word) (heap : Memory) (t : Arena) : Prop where
  /-- Every input has a witness. -/
  count : wits.length = ins.length
  /-- The inputs. -/
  inputs : InputsRead G r A P ins ps heap t
  /-- The outputs. -/
  outputs : OutputsRead G r B O outs qs heap t
  /-- The witnesses. -/
  witnesses : StacksRead G heap A t.kept wits D Q

/-- The arrays of the transaction. -/
def arrayRanges (A P B O : Word) (i o : Nat) : List (Word × Nat) :=
  [(B, 32 * o), (O, 8 * o), (A, 96 * i), (P, 8 * i)]

variable {G : Program} {r : Nat → Word} {A P B O : Word} {ins : List TxIn} {outs : List TxOut}
  {ps qs : Nat → Word} {m heap : Memory} {s t : Arena} {W K : List (Word × Nat)} {c : Nat}

/-- The part of an input that does not belong to the witness. -/
theorem InputFields.same {a p : Word} {x : TxIn} (h : InputFields a m p x)
    (one : Same (a, 64) m heap) (two : Same (a + 88#64, 8) m heap)
    (three : Same (p, x.scriptSig.code.val.length) m heap) : InputFields a heap p x where
  hash i lt := (one.byte (Nat.lt_of_lt_of_le lt (by
    rw [Hash256.bytes, x.prevout.txid.length_val]; decide))).trans (h.hash i lt)
  index := (one.read (by region)).trans h.index
  ptr := (one.read (by region)).trans h.ptr
  len := (one.read (by region)).trans h.len
  cap := (one.read (by region)).trans h.cap
  script i lt := (three.byte lt).trans (h.script i lt)
  sequence := (two.read (by region)).trans h.sequence

/-- The witnesses do not change the other parts of the inputs. -/
theorem InputsRead.outside (h : InputsRead G r A P ins ps m s) (inA : (A, 96 * ins.length) ∈ W)
    (inP : (P, 8 * ins.length) ∈ W) (apart : Apart (A, 96 * ins.length) (P, 8 * ins.length))
    (other : Outside W (InStacks A ins.length) m heap) (kept : ∀ q ∈ s.kept, Same q m heap)
    (sub : Inside s.kept t.kept) (msg : Same (r 10 + 8#64, 24) m heap) :
    InputsRead G r A P ins ps heap t where
  rows := h.rows
  cells := h.cells
  few := h.few
  read := by
    have few := h.few
    have far {j o n : Nat} (lt : j < ins.length) (fit : o + n ≤ 96) (out : o + n ≤ 64 ∨ 88 ≤ o)
        {x : Word} (hit : Hits (A + BitVec.ofNat 64 (96 * j + o), n) x) :
        Hits (A, 96 * ins.length) x ∧ ¬ InStacks A ins.length x := by
      refine ⟨RV64.Chain.part_slice (by omega) x hit, fun ⟨i, lt', hit'⟩ => ?_⟩
      rw [stackCell_eq] at hit'
      exact parts_apart (n := 96 * ins.length) (by omega) (by omega) (by omega) (by omega) x
        hit hit'
    refine ⟨fun j lt => ?_, fun j lt q mem x hit => ?_, fun j lt => ?_⟩
    · refine (h.read.items j lt).same (fun x hit => ?_) (fun x hit => ?_)
        (same_inside (h.read.inside j lt) kept)
      · obtain ⟨one, two⟩ := far (o := 0) (n := 64) lt (by omega) (by omega) hit
        exact other _ inA x one two
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hit
        obtain ⟨one, two⟩ := far (o := 88) (n := 8) lt (by omega) (by omega) hit
        exact other _ inA x one two
    · obtain ⟨u, at_, other⟩ := h.read.inside j lt q mem x hit
      exact sub u at_ x other
    · refine .trans (Same.read (r := (P, 8 * ins.length)) (fun x hit => ?_)
        (RV64.Chain.part_slice (by omega))) (h.read.ptrs j lt)
      refine other _ inP x hit fun ⟨i, lt', hit'⟩ => apart x ?_ hit
      rw [stackCell_eq] at hit'
      exact RV64.Chain.part_slice (by omega) x hit'
  shown := h.shown
  ptr := (msg.read (by region)).trans h.ptr
  len := (msg.read (by region)).trans h.len
  cap := (msg.read (by region)).trans h.cap

/-- Stores to other places keep the outputs. -/
theorem OutputsRead.same (h : OutputsRead G r B O outs qs m s)
    (one : Same (B, 32 * outs.length) m heap) (two : Same (O, 8 * outs.length) m heap)
    (kept : ∀ q ∈ s.kept, Same q m heap) (sub : Inside s.kept t.kept)
    (msg : Same (r 10 + 32#64, 24) m heap) : OutputsRead G r B O outs qs heap t where
  rows := h.rows
  cells := h.cells
  few := h.few
  read := RowsRead.same h.read output_framed one two kept sub
  shown := h.shown
  ptr := (msg.read (by region)).trans h.ptr
  len := (msg.read (by region)).trans h.len
  cap := (msg.read (by region)).trans h.cap

/-- Fresh inputs have empty witnesses. -/
theorem StacksRead.blank (h : ∀ j < c, InputBlank (A + BitVec.ofNat 64 (96 * j)) m) :
    StacksRead G m A K (List.replicate c ⟨[], by simp⟩) (fun _ => 0#64) fun _ _ => 0#64 := by
  have low {j : Nat} (lt : j < (List.replicate c (⟨[], by simp⟩ : WitnessStack)).length) :
      j < c := by rwa [List.length_replicate] at lt
  constructor
  · intro j lt
    have := h j (low lt)
    unfold InputBlank at this
    rv_fact
  · intro j lt
    have := h j (low lt)
    unfold InputBlank at this
    rw [List.getElem_replicate]
    rv_fact
    rfl
  · intro j lt
    have := h j (low lt)
    unfold InputBlank at this
    rw [List.getElem_replicate]
    rv_fact
    rfl
  · intro j lt
    rw [List.getElem_replicate]
    have none (permit : Word → Prop) : Span permit 0#64 0 :=
      ⟨by decide, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    exact ⟨⟨rfl, none _⟩, none _⟩
  · intro j lt
    rw [List.getElem_replicate]
    exact ⟨fun i lt => absurd lt (Nat.not_lt_zero i), fun i lt => absurd lt (Nat.not_lt_zero i),
      fun i lt => absurd lt (Nat.not_lt_zero i)⟩

end BtcLean.Impl.ISA.RV64.Decode

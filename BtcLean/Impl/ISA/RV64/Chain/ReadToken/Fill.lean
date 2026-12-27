import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # The copy loops of Core's script reader

  The reader copies the data of a token byte by byte. One loop fills a block of
  sufficient size, the other one fills a new block.

  Checked claims:
  * `readFill`, `readMove`: after the loop the block has the data, and no other
    byte has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d : Word} {c e : Nat} {old bytes data : List UInt8} {m mid heap : Memory}

/-- The first `i` of the bytes `data` are at `d`. -/
def Written (d : Word) (data : List UInt8) (i : Nat) (m : Memory) : Prop :=
  ∀ j, j < i → ∀ lt : j < data.length, m (d + word j) = data[j].toBitVec

/-- Nothing is written yet. -/
theorem written_zero : Written d data 0 m := fun _ no => absurd no (Nat.not_lt_zero _)

/-- One more byte is written. -/
theorem Written.next {src : Word} {i : Nat} (h : Written d data i heap) (lt : i < data.length)
    (small : data.length ≤ 2 ^ 64) (source : BytesAt p src data heap)
    (stores : Changes [(d + BitVec.ofNat 64 i, 1)] heap mid)
    (read : readLE mid (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1) :
    Written d data (i + 1) mid := by
  intro j le inside
  rcases Nat.lt_succ_iff_lt_or_eq.mp le with before | rfl
  · rw [← h j before inside]
    refine stores _ fun q mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    refine Nat.not_lt.mp fun hit => ?_
    have := slice_apart (a := d) (o := j) (k := 1) (q := i) (j := 1) (by omega) (by omega)
    refine this _ hit ?_
    rw [Hits]
    change (d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 j)).toNat < 1
    rw [BitVec.sub_self]
    decide
  · rw [← source.same j inside]
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at read
    have low (x : BitVec 8) : (x.zeroExtend 64).setWidth 8 = x := by simp
    rw [word, ← low (mid _), read, low]

/-- The registers that the copy loops keep. -/
def loopKept : List Nat := [1, 2, 3, 4, 8, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- The loop that fills a block of sufficient size. -/
theorem readFill {src : Word} {i j : Nat} (more : i + (j + 1) = data.length)
    (code : Linked p CoreBlockRV64.image heap) (source : BytesAt p src data heap)
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (written : Written d data i heap) (u14 : u 14 = src + BitVec.ofNat 64 i)
    (u15 : u 15 = d + BitVec.ofNat 64 i) (u11 : u 11 = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 492#64, u, heap⟩
      (Reached (coreRV64GetScriptOpBase + 508#64) fun q out =>
        Changes [(d, data.length)] heap out ∧ Written d data data.length out ∧
          Keeps loopKept q u) := by
  induction j using Nat.strong_induction_on generalizing i u heap with
  | _ j ih =>
  have code' := code .getScriptOp
  have codeAt := fun _ : Unit => code
  have sourceAt := fun _ : Unit => source
  have from_ := shown_slice source.given.shown (o := i) (k := 1) (by omega)
  have to_ := owned_slice dst (o := i) (k := 1) (by omega)
  have off : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    apart_fixed source.given.fixed to_.write .refl (part_slice (by omega))
  have part : Part (d + BitVec.ofNat 64 i, 1) (d, data.length) := part_slice (by omega)
  rv_run code' 508 492
  refine leads_pause (known := fun out => Changes [(d + BitVec.ofNat 64 i, 1)] heap out ∧
    readLE out (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1)
    ⟨by region, by rv_fact; exact clip_byte _ _⟩ ?_
  rintro out ⟨stores, read⟩
  replace code := codeAt ()
  replace source := sourceAt ()
  have next := written.next (by omega) (by omega) source stores read
  have same := changes_frozen (p := p) stores (by simpa using to_.write)
  have changes : Changes [(d, data.length)] heap out := changes_parts stores (by
    simpa using part)
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rw [step, step]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have last : i + 1 = data.length := by
      by_contra ne
      exact offsets_ne (by omega) (by omega) yes.symm
    rw [last] at next
    exact reached ⟨changes, next, by rv_keeps⟩
  · cases j with
    | zero => exact absurd (by rw [← more]) no
    | succ j =>
      refine (ih j (Nat.lt_succ_self j) (i := i + 1) (by omega) (code.frozen same) (source.frozen
        same) next (by rv_fact) (by rv_fact) (by rv_fact)).mono ?_
      rintro t ⟨at_, rest, all, kept⟩
      refine ⟨at_, changes.trans rest, all, fun k mem => (kept k mem).trans ?_⟩
      revert k mem
      change Keeps loopKept _ u
      rv_keeps

set_option maxRecDepth 65536 in
/-- The loop that fills a new block. -/
theorem readMove {src : Word} {i j : Nat} (more : i + (j + 1) = data.length)
    (code : Linked p CoreBlockRV64.image heap) (source : BytesAt p src data heap)
    (dst : Owned p.readable p.writable 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (written : Written d data i heap) (u9 : u 9 = src + BitVec.ofNat 64 i)
    (u15 : u 15 = d + BitVec.ofNat 64 i) (u11 : u 11 = d + BitVec.ofNat 64 data.length) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 334#64, u, heap⟩
      (Reached (coreRV64GetScriptOpBase + 350#64) fun q out =>
        Changes [(d, data.length)] heap out ∧ Written d data data.length out ∧
          Keeps loopKept q u) := by
  induction j using Nat.strong_induction_on generalizing i u heap with
  | _ j ih =>
  have code' := code .getScriptOp
  have codeAt := fun _ : Unit => code
  have sourceAt := fun _ : Unit => source
  have from_ := shown_slice source.given.shown (o := i) (k := 1) (by omega)
  have to_ := owned_slice dst (o := i) (k := 1) (by omega)
  have off : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    apart_fixed source.given.fixed to_.write .refl (part_slice (by omega))
  have part : Part (d + BitVec.ofNat 64 i, 1) (d, data.length) := part_slice (by omega)
  rv_run code' 350 334
  refine leads_pause (known := fun out => Changes [(d + BitVec.ofNat 64 i, 1)] heap out ∧
    readLE out (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1)
    ⟨by region, by rv_fact; exact clip_byte _ _⟩ ?_
  rintro out ⟨stores, read⟩
  replace code := codeAt ()
  replace source := sourceAt ()
  have next := written.next (by omega) (by omega) source stores read
  have same := changes_frozen (p := p) stores (by simpa using to_.write)
  have changes : Changes [(d, data.length)] heap out := changes_parts stores (by
    simpa using part)
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rw [step, step]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have last : i + 1 = data.length := by
      by_contra ne
      exact offsets_ne (by omega) (by omega) yes.symm
    rw [last] at next
    exact reached ⟨changes, next, by rv_keeps⟩
  · cases j with
    | zero => exact absurd (by rw [← more]) no
    | succ j =>
      refine (ih j (Nat.lt_succ_self j) (i := i + 1) (by omega) (code.frozen same) (source.frozen
        same) next (by rv_fact) (by rv_fact) (by rv_fact)).mono ?_
      rintro t ⟨at_, rest, all, kept⟩
      refine ⟨at_, changes.trans rest, all, fun k mem => (kept k mem).trans ?_⟩
      revert k mem
      change Keeps loopKept _ u
      rv_keeps

end BtcLean.Impl.ISA.RV64.Chain

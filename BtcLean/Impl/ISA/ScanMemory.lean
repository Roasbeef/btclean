import BtcLean.Impl.ISA.Outcome

/-!
  # What survives a complete scanner invocation

  The outer footprint includes both the scanner frame and the stack
  needed by Next. Its base is below the scanner's SP. The invariant
  therefore survives initialization, a pushed return address and any
  number of whole-token calls.

  Checked claims:
  * Protected reads outside the combined frame survive the prologue,
    stack writes and nested calls.
  * Those reads recover the exact opcode records, linked symbols and
    their placement for the next iteration.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)

variable {m heap out : Memory} {protect : Word → Prop} {a p sp v : Word}
  {n k : Nat} {w : Footprint}

/-- Initialization only writes the subframe reserved by the scanner. -/
theorem Outside.initial (first : Framed m out sp k)
    (inside : ∀ p n', DisjointRead a n p n' → DisjointRead sp k p n') :
    Outside protect a n m out :=
  fun p width _ safe => first p width (inside p width safe)

/-- A nested CALL may overwrite its own slot in the larger stack region. -/
theorem Outside.push (same : Outside protect a n m heap)
    (inside : ∀ p n', DisjointRead a n p n' → Apart sp p n') :
    Outside protect a n m (store64 heap sp v) :=
  fun p width live safe => ((inside p width safe).read_store _ _).trans (same p width live safe)

/-- The outer frame absorbs the writes of a nested tokenizer call. -/
theorem Outside.next (same : Outside protect a n m heap)
    (nested : w.Preserves protect heap out)
    (inside : ∀ p n', DisjointRead a n p n' → w.Away p n') : Outside protect a n m out :=
  fun p width live safe =>
    (nested p width live (inside p width safe)).trans (same p width live safe)

/-- A protected symbol outside the entire stack remains available for
the next call, with unchanged placement and protection guarantees. -/
theorem Footprint.Image.refresh {code : Array (BitVec 8)}
    (img : w.Image protect m p code) (same : Outside protect a n m out)
    (safe : DisjointRead a n p code.size) : w.Image protect out p code :=
  ⟨same.mapped img.2.1 safe img.1, img.2⟩

/-- A protected table outside the stack still contains the original
pinned opcode records, including the name pointers and lengths. -/
theorem Outside.records {records : Array (BitVec 256)} (same : Outside protect a n m out)
    (covered : Span protect p (256 * 32)) (safe : DisjointRead a n p (256 * 32))
    (mapped : RecordsMapped p records m) (size : records.size = 256) :
    RecordsMapped p records out := by
  intro i hi j hj
  refine Eq.trans ?_ (mapped i hi j hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same.byte covered safe (show i * 32 + j < 256 * 32 by omega)

end BtcLean.Impl.ISA.Tokenizer

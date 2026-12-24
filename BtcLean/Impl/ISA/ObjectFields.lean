import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.SegwitFields

/-!
  # Stores to the fields of one object

  A routine that fills an object changes nothing else. Each field that it
  stored stays known while it stores the other fields.

  Checked claims:
  * A store to one field keeps the known fields that it does not overlap.
  * The stores to an owned object miss the inputs of the routine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Since the memory `first`, only the object of `n` bytes at `o` changed, and
it holds the fields `l`. -/
structure Filled (o : Word) (n : Nat) (first : Memory) (l : Fields) (m : Memory) : Prop where
  /-- Nothing else changed. -/
  writes : Changes [(o, n)] first m
  /-- The fields lie in the object. -/
  inside : ∀ f ∈ l, f.1 + f.2.1 ≤ n
  /-- Their values. -/
  holds : Holds m o l

variable {o w x : Word} {n off k : Nat} {first m : Memory} {l : Fields}

/-- One store to the object. -/
theorem Filled.store (h : Filled o n first l m) (small : o.toNat + n ≤ 2 ^ 64) (off k : Nat)
    (avoid : Avoid l [(off, k)] n) (inner : off + k ≤ n)
    (value : readLE (storeLE k m (o + word off) w) (o + word off) k = x) :
    Filled o n first ((off, k, x) :: l) (storeLE k m (o + word off) w) where
  writes := h.writes.trans (.store (List.mem_singleton_self _) inner rfl _ _)
  inside f mem := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact inner
    exact h.inside f mem
  holds := by
    refine Holds.cons (q := (off, k, x)) (fun f mem => ?_) value
    have away := (avoid f mem).2 (off, k) (List.mem_singleton_self _)
    have fits := h.inside f mem
    refine (DisjointRead.read_store ?_ _ _).trans (h.holds f mem)
    have bound := o.isLt
    intro i hi
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    dsimp only at away
    omega

/-- A write to an owned object spares a range of inputs. -/
theorem GoOwned.spare {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    (own : GoOwned p H a I o n m) {b : Word} (span : Span I b k) : Clear [(o, n)] b k :=
  .single fun i hi => own.apart _ (span.2 i hi)

/-- The byte in a field of one byte. -/
theorem byte_of_read {a : Word} {b : BitVec 8} (h : readLE m a 1 = b.zeroExtend 64) : m a = b := by
  have same : readLE m a 1 = (m a).zeroExtend 64 := by simp [readLE]
  rw [same] at h
  bv_decide

/-- Two reads of one byte. -/
theorem byte_same {heap : Memory} {a : Word} (h : readLE heap a 1 = readLE m a 1) :
    heap a = m a := byte_of_read (h.trans (by simp [readLE]))

end BtcLean.Impl.ISA

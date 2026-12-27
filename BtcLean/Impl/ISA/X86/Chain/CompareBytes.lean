import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.CompareLibrary

/-!
  # A comparison of bytes in Core's block validation on x86-64

  Core calls `memcmp` of the C library. The contract is the one of the interpreter. Here
  the result has the form that the RV64 proofs use.

  Checked claims:
  * `response_order`: the sign of the low half of the result is the order of the first
    bytes that differ.
  * `order_pushed`: the return address of the call does not matter.
  * `leads_order`: a call of `memcmp` returns such a result.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Order changes_copy)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {a b v : Word} {n al be : Nat}

/-- The result as a word with a sign. -/
def signed (v : Word) : Word := (v.setWidth 32).signExtend 64

private theorem bytes_get (m : Memory) (a : Word) {n i : Nat} (lt : i < n) :
    (Core.Memcmp.bytes m a n)[i]'(by simpa [Core.Memcmp.bytes] using lt) =
      UInt8.ofBitVec (m (a + word i)) := by
  simp [Core.Memcmp.bytes]

private theorem bytes_length (m : Memory) (a : Word) (n : Nat) :
    (Core.Memcmp.bytes m a n).length = n := by simp [Core.Memcmp.bytes]

private theorem negative (x : BitVec 32) (c d : Nat) (same : compare x.toInt 0 = compare c d)
    (ne : c ≠ d) : x ≠ 0#32 ∧ (x.toInt < 0 ↔ c < d) := by
  rcases Nat.lt_trichotomy c d with less | eq | more
  · have := compare_lt_iff_lt.mp (same.trans (compare_lt_iff_lt.mpr less))
    exact ⟨fun zero => by subst zero; exact absurd this (by decide), iff_of_true this less⟩
  · exact absurd eq ne
  · have := compare_gt_iff_gt.mp (same.trans (compare_gt_iff_gt.mpr more))
    exact ⟨fun zero => by subst zero; exact absurd this (by decide),
      iff_of_false (by omega) (by omega)⟩

/-- The result of the first machine's contract in the terms of the RV64 proofs. -/
theorem response_order (h : Core.Memcmp.Response m a b n v) : Order m a b n (signed v) := by
  refine ⟨v.setWidth 32, rfl, fun same => ?_, fun i lt before differ => ?_⟩
  · refine (Core.Memcmp.Result.zero h).mpr
      (List.ext_getElem (by simp [bytes_length]) fun i one two => ?_)
    have lt : i < n := by rwa [bytes_length] at one
    rw [bytes_get m a lt, bytes_get m b lt, same i lt]
  · have front : (Core.Memcmp.bytes m a n).take i = (Core.Memcmp.bytes m b n).take i := by
      refine List.ext_getElem (by simp [bytes_length]) fun j one two => ?_
      have less : j < i := by
        rw [List.length_take] at one
        omega
      rw [List.getElem_take, List.getElem_take, bytes_get m a (less.trans lt),
        bytes_get m b (less.trans lt), before j less]
    have ne : UInt8.ofBitVec (m (a + word i)) ≠ UInt8.ofBitVec (m (b + word i)) :=
      fun same => differ (congrArg UInt8.toBitVec same)
    rw [Core.Memcmp.Response, ← List.take_append_drop i (Core.Memcmp.bytes m a n),
      ← List.take_append_drop i (Core.Memcmp.bytes m b n), front,
      List.drop_eq_getElem_cons (l := Core.Memcmp.bytes m a n) (by rwa [bytes_length]),
      List.drop_eq_getElem_cons (l := Core.Memcmp.bytes m b n) (by rwa [bytes_length]),
      Core.Memcmp.Result.prefix,
      bytes_get m a lt, bytes_get m b lt, Core.Memcmp.Result.first ne] at h
    exact negative _ _ _ h fun same => differ (BitVec.eq_of_toNat_eq same)

/-- The sign is the one of the low half. -/
theorem signed_toInt : (signed v).toInt = (v.setWidth 32).toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

/-- The call stores its return address elsewhere, so the comparison is the one of the
old memory. -/
theorem order_pushed {c w : Word} (order : Order (storeLE 8 m c w) a b n v)
    (one : Apart (c, 8) (a, n)) (two : Apart (c, 8) (b, n)) : Order m a b n v := by
  have stores : Changes [(c, 8)] m (storeLE 8 m c w) :=
    changes_store (fun _ _ => rfl) .refl (.head _) w
  have one := changes_copy stores (List.forall_mem_singleton.mpr one)
  have two := changes_copy stores (List.forall_mem_singleton.mpr two)
  obtain ⟨x, same, equal, first⟩ := order
  refine ⟨x, same, fun all => equal fun i lt => ?_, fun i lt before differ => ?_⟩
  · exact (one i lt).trans ((all i lt).trans (two i lt).symm)
  · have := first i lt (fun j less => (one j (less.trans lt)).trans
      ((before j less).trans (two j (less.trans lt)).symm)) fun same =>
        differ ((one i lt).symm.trans (same.trans (two i lt)))
    rwa [one i lt, two i lt] at this

/-- A call of `memcmp`. -/
theorem leads_order (cover : lib.Covers (compareLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (count : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (left : Shown (reads p) al (r 7, n)) (right : Shown (reads p) be (r 6, n))
    (one : Apart (r 4 - 4096#64, 4104) (r 7, n)) (two : Apart (r 4 - 4096#64, 4104) (r 6, n)) :
    Leads p lib ⟨365680#64, r, f, m, fs⟩ (Returned saved ⟨365680#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q _ => Order m (r 7) (r 6) n (signed (q 0))) := by
  have size : (r 2).toNat = n := by rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  obtain ⟨ready, live, allowed⟩ := cover ⟨365680#64, r, f, m, fs⟩ ⟨rfl, by
      refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, by rw [size]; exact left.read, by rw [size]; exact right.read,
      by rw [size]; exact one.reads, by rw [size]; exact two.reads⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, order⟩ := allowed t reply
  simp only [size] at order
  exact .of back changes (response_order order)

end BtcLean.Impl.ISA.X86.Chain

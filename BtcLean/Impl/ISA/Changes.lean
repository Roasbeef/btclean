import BtcLean.Impl.ISA.ShaReply

/-!
  # Memory changes confined to a list of ranges

  A signing routine writes its locals, its hash context and the stack
  below its frame, often many times each. One list of ranges bounds all
  of those writes. The property concerns single bytes, so it composes
  across machine stores and modeled library replies alike.

  Checked claims:
  * Two consecutive memories inside the same ranges compose.
  * Every read disjoint from all ranges keeps its value.
  * A framed update or a store within one listed range is covered.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A byte lies outside every listed range. -/
def Outside (rs : List (Word × Nat)) (x : Word) : Prop :=
  ∀ r ∈ rs, r.2 ≤ (x - r.1).toNat

/-- Only bytes in the listed ranges can differ. -/
def Changes (rs : List (Word × Nat)) (m heap : Memory) : Prop :=
  ∀ x, Outside rs x → heap x = m x

/-- A whole read lies outside every listed range. -/
def Clear (rs : List (Word × Nat)) (a : Word) (n : Nat) : Prop :=
  ∀ r ∈ rs, DisjointRead r.1 r.2 a n

variable {rs qs : List (Word × Nat)} {m heap out : Memory} {a base : Word} {n size : Nat}

/-- Unchanged memory satisfies every bound. -/
theorem Changes.refl : Changes rs m m := fun _ _ => rfl

/-- Consecutive changes inside the same ranges compose. -/
theorem Changes.trans (h : Changes rs m heap) (k : Changes rs heap out) : Changes rs m out :=
  fun x gap => (k x gap).trans (h x gap)

/-- Adding ranges weakens the bound. -/
theorem Changes.mono (h : Changes rs m heap) (sub : ∀ r ∈ rs, r ∈ qs) : Changes qs m heap :=
  fun x gap => h x fun r mem => gap r (sub r mem)

/-- A subrange that stays clear follows from its enclosing range. -/
theorem Clear.field (h : Clear rs a n) (off count : Nat) (fits : off + count ≤ n) :
    Clear rs (a + BitVec.ofNat 64 off) count :=
  fun r mem => (h r mem).field off count fits

/-- One disjoint range is a clear list. -/
theorem Clear.single {b : Word} {k : Nat} (h : DisjointRead b k a n) : Clear [(b, k)] a n :=
  fun _ mem => List.mem_singleton.mp mem ▸ h

/-- Every byte of a clear range keeps its value. -/
theorem Changes.byte (h : Changes rs m heap) (gap : Clear rs a n) {i : Nat} (lt : i < n) :
    heap (a + word i) = m (a + word i) :=
  h _ fun r mem => gap r mem i lt

/-- A read of a clear range keeps its value. -/
theorem Changes.read (h : Changes rs m heap) (gap : Clear rs a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih fun r mem i lt => gap r mem i (by omega)]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (h.byte gap (Nat.lt_succ_self n))

/-- The writer reads the same argument from a clear range. -/
theorem Changes.argument {len : Word} (h : Changes rs m heap) (gap : Clear rs a len.toNat) :
    ShaReply.argument heap a len = ShaReply.argument m a len := by
  unfold ShaReply.argument
  congr 1
  funext i
  rw [h.byte gap i.isLt]

/-- Mapped code outside the ranges stays mapped. -/
theorem Changes.mapped {code : Array (BitVec 8)} (h : Changes rs m heap)
    (gap : Clear rs base code.size) (image : Mapped base code m) : Mapped base code heap :=
  fun i lt => (h.byte gap lt).trans (image i lt)

/-- An update framed by a listed range changes only listed bytes. -/
theorem Changes.framed (h : Scan.Framed m heap base size) (mem : (base, size) ∈ rs) :
    Changes rs m heap := by
  intro x gap
  have apart : DisjointRead base size x 1 := by
    intro i lt
    obtain rfl : i = 0 := by omega
    simpa using gap _ mem
  simpa [word] using h.byte apart (Nat.lt_succ_self 0)

/-- A store within a listed range changes only listed bytes. -/
theorem Changes.store {width off : Nat} (mem : (base, size) ∈ rs) (fits : off + width ≤ size)
    (at_ : a = base + BitVec.ofNat 64 off) (m : Memory) (v : Word) :
    Changes rs m (storeLE width m a v) := by
  subst at_
  exact Changes.framed (fun _ _ gap => (gap.storeField off width fits).read_store m v) mem

end BtcLean.Impl.ISA

import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.ShaStreamWrite

/-!
  # The SHA-256 digest behind a Go writer

  A serializer gets an io.Writer whose concrete value is a SHA-256 digest. The
  bytes written so far are the state of the digest.

  Checked claims:
  * The digest keeps its stream across effects that spare it.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The digest at `d` holds the bytes of `msg`. -/
structure GoSink (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (d : Word)
    (msg : List UInt8) (m : Memory) : Prop extends GoOwned p H a I d 120 m where
  /-- The digest is aligned. -/
  aligned : d.toNat % 8 = 0
  /-- Its state is the hash state of the message. -/
  stream : ShaStream.At m d msg

namespace GoSink

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {d : Word}
  {I : Word → Prop} {m heap : Memory} {rs : List (Word × Nat)} {cost : Nat} {msg : List UInt8}

/-- The stream depends only on the bytes of the digest. -/
theorem stream_same (h : ShaStream.At m d msg)
    (same : ∀ i < 120, heap (d + word i) = m (d + word i)) :
    ShaStream.At heap d msg := by
  have read (off n : Nat) (fits : off + n ≤ 120) :
      readLE heap (d + word off) n = readLE m (d + word off) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [readLE, readLE, ih (by omega)]
      have byte := same (off + n) (by omega)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
      exact congrArg (fun b : BitVec 8 => readLE m (d + word off) n |||
        (b.zeroExtend 64 <<< (8 * n))) byte
  refine ⟨h.bound, fun j => (congrArg (BitVec.truncate 32) (read _ 4 (by omega))).trans (h.limbs j),
    fun j hj => ?_, (read 96 8 (by decide)).trans h.used,
    (read 104 8 (by decide)).trans h.total, (same 112 (by decide)).trans h.variant⟩
  have lt := hj.trans (Sha256.pending_lt msg)
  have byte := same (32 + j) (by omega)
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
  exact byte.trans (h.tail j hj)

/-- The digest after an effect that spares it. -/
theorem after (h : GoSink p H a I d msg m) (e : GoEffect p C H a.sp rs cost m heap)
    (spare : Clear rs d 120) : GoSink p H a I d msg heap :=
  { h with
    toGoOwned := h.toGoOwned.after e.grown
    stream := stream_same h.stream fun i hi => e.kept _ (h.safe.2 i hi)
      fun r mem => spare r mem i hi }

/-- The digest as seen by a callee at the same stack pointer. -/
theorem enter {J : Word → Prop} {g : Word} {start : Memory} {k top : Nat}
    (h : GoSink p H a I d msg m) (f : GoFrame p H a g J start m) (deep : k ≤ a.depth)
    (fits : top ≤ a.top) : GoSink p H ⟨a.sp, k, top⟩ I d msg m :=
  ⟨h.toGoOwned.enter f deep fits, h.aligned, h.stream⟩

end GoSink

end BtcLean.Impl.ISA

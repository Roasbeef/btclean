import BtcLean.Impl.ISA.SliceAt

/-!
  # A Go slice among the inputs of a routine

  A routine receives a slice in three registers and may pass it on or store it.
  The bytes belong to the inputs, so they stay the same while the routine runs.

  Checked claims:
  * The slice is a valid argument for every callee.
  * A prefix of the slice with the same capacity is again a slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers hold a slice with these bytes in permitted memory. -/
structure SliceReg (P : Word → Prop) (m : Memory) (ptr len cap : Word) (bytes : List UInt8) :
    Prop where
  /-- The length. -/
  size : len = word bytes.length
  /-- The slice fits its capacity, which is a positive machine integer. -/
  room : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63
  /-- The bytes lie in permitted memory. -/
  span : Span P ptr bytes.length
  /-- The bytes. -/
  bytes : ShaReply.argument m ptr (word bytes.length) = bytes

namespace SliceReg

variable {P Q : Word → Prop} {m heap : Memory} {ptr len cap : Word} {bytes : List UInt8}

/-- The length does not wrap. -/
theorem small (h : SliceReg P m ptr len cap bytes) : (word bytes.length).toNat = bytes.length :=
  Nat.mod_eq_of_lt (by have := h.room; have := cap.isLt; omega)

/-- The bytes in memory. -/
theorem byte (h : SliceReg P m ptr len cap bytes) (i : Nat) (hi : i < bytes.length) :
    m (ptr + word i) = bytes[i].toBitVec := by
  have eq := congrArg (·[i]?) h.bytes
  simp only [ShaReply.argument, List.getElem?_ofFn, h.small, hi, dite_true,
    List.getElem?_eq_getElem hi, Option.some.injEq] at eq
  rw [← eq]

/-- The slice stays valid if its bytes do. -/
theorem kept (h : SliceReg P m ptr len cap bytes) (same : ∀ x, P x → heap x = m x)
    (sub : ∀ x, P x → Q x) : SliceReg Q heap ptr len cap bytes := by
  refine ⟨h.size, h.room, h.span.mono sub, Eq.trans ?_ h.bytes⟩
  unfold ShaReply.argument
  congr 1
  funext j
  exact congrArg UInt8.ofBitVec (same _ (h.span.2 j (j.isLt.trans_eq h.small)))

/-- The slice as an argument of a callee. -/
theorem arg {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {start : Memory}
    {g : Word} {d top : Nat} (h : SliceReg (fun x => p.readable x ∧ I x) start ptr len cap bytes)
    (f : GoFrame p H a g I start m) (deep : d ≤ a.depth) (fits : top ≤ a.top) :
    SliceArg p H ⟨a.sp, d, top⟩ m ptr len cap bytes := by
  have now := h.kept (heap := m) (fun x mem => f.same x mem.2) fun _ => id
  exact ⟨h.size, h.room, (Source.input f (h.span.mono fun _ h => h.1)
    (h.span.mono fun _ h => h.2)).enter f deep fits, by rw [h.size]; exact now.bytes⟩

/-- A prefix with the same capacity. -/
theorem take (h : SliceReg P m ptr len cap bytes) (n : Nat) (le : n ≤ bytes.length) :
    SliceReg P m ptr (word n) cap (bytes.take n) := by
  have size : (bytes.take n).length = n := List.length_take_of_le le
  refine ⟨by rw [size], by rw [size]; exact ⟨le.trans h.room.1, h.room.2⟩, ?_, ?_⟩
  · rw [size]
    simpa [word] using h.span.field 0 n (by omega)
  rw [size]
  refine List.ext_getElem ?_ fun i hi hj => ?_
  · simp only [ShaReply.argument, List.length_ofFn, size]
    exact Nat.mod_eq_of_lt (by have := h.room; have := cap.isLt; omega)
  have lt : i < bytes.length := by rw [size] at hj; omega
  simp only [ShaReply.argument, List.getElem_ofFn, List.getElem_take]
  exact (congrArg UInt8.ofBitVec (h.byte i lt)).trans rfl

/-- A header in memory with the same three words. -/
theorem at_ {a : Word} (h : SliceReg P m ptr len cap bytes) (first : readLE m a 8 = ptr)
    (second : readLE m (a + 8) 8 = len) (third : readLE m (a + 16) 8 = cap) :
    SliceAt P m a bytes :=
  ⟨second.trans h.size, by rw [third]; exact h.room, by rw [first]; exact h.span,
    by rw [first]; exact h.bytes⟩

end SliceReg

end BtcLean.Impl.ISA

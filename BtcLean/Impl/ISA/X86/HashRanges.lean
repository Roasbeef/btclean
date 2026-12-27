import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.HashRanges
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.Wide.Go

/-!
  # The ranges of a call of a Go function on x86-64

  The proofs about the code of a function name the memory that it uses as a list of ranges
  without common addresses, and they look only at addresses in the low canonical half. The
  proofs about its callers describe the same memory by the stack area, the goroutine and the
  bytes in use. This module goes from one form to the other. Most facts do not depend on the
  machine, so the module on RV64 already has them.

  Checked claims:
  * A frame is also a frame under the permissions that are restricted to canonical addresses.
  * The function's part of the stack, the return address and the argument slots form one
    range. It is apart from everything outside the stack area.
  * Changes below the stack pointer and of the mark have no effect for the caller.
-/

namespace BtcLean.Impl.ISA.X86.HashRanges

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.HashRanges (ends mark_nat)
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide (user reads writes)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start m heap : Memory} {a : StackArea}
  {depth top n k : Nat} {sp g : Word} {r : Word × Nat} {rs : List (Word × Nat)}

/-- The same frame, with the permissions on canonical addresses. -/
theorem frame (u : Canonical p) (f : GoFrame p H a g I start m) :
    GoFrame (user p) H a g I start m where
  held := ⟨f.held.deep, u.write f.held.write, u.read f.held.read, f.held.records⟩
  aligned := f.aligned
  used := f.used
  guard := ⟨f.guard.1, u.read f.guard.2.1, f.guard.2.2⟩
  bound := f.bound
  mark on :=
    have ⟨at_, read, write, own⟩ := f.mark on
    ⟨at_, ⟨u _ (.inl read), read⟩, ⟨u _ (.inr (.inl write)), write⟩, own⟩
  off := f.off
  same := f.same
  safe := f.safe

section

variable (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)

include f

/-- The return address can be read. -/
theorem link (fits : 8 ≤ top) : Shown p.readable 8 (sp, 8) := by
  have read := f.held.high (off := 0) (n := 8) f.held.read (by dsimp only; omega)
  rw [BitVec.add_zero] at read
  exact ⟨f.aligned, read⟩

/-- There is enough stack. -/
theorem room {q : Nat → Word} (at_ : q 4 = sp) (routine : q 14 = g) (deep : n ≤ depth) :
    Wide.Room m q n := by
  have bound := f.bound
  dsimp only at bound
  unfold Wide.Room
  rw [at_, routine, show readLE m (g + 16#64) 8 = readLE start (g + 16) 8 from
    f.read f.guard.2.2]
  omega

/-- An address of the function's part of the stack, of the return address or of the argument
slots, as a number. -/
theorem whole_nat {x : Word} (hit : Hits (sp - BitVec.ofNat 64 n, n + (8 + k)) x)
    (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    sp.toNat ≤ x.toNat + n ∧ x.toNat < sp.toNat + (8 + k) := by
  have ends := ends f
  have low := StackArea.below_nat (sp := sp) (k := n) (by omega)
  change (sp - BitVec.ofNat 64 n).toNat = _ at low
  unfold Hits at hit
  rw [BitVec.toNat_sub] at hit
  dsimp only at hit
  have := x.isLt
  omega

/-- The function's part of the stack, the return address and the argument slots are apart from
everything outside the area. -/
theorem whole_apart (off : ∀ x, Hits r x → StackArea.Off ⟨sp, depth, top⟩ x) (deep : n ≤ depth)
    (fits : 8 + k ≤ top) : Apart (sp - BitVec.ofNat 64 n, n + (8 + k)) r := by
  intro x hit other
  have away := off x other
  have ends := ends f
  have at_ := whole_nat f hit deep fits
  have base := StackArea.below_nat (sp := sp) (k := depth) (by omega)
  unfold StackArea.Off at away
  rw [BitVec.toNat_sub] at away
  dsimp only at away
  have := x.isLt
  omega

/-- They are apart from the mark. -/
theorem whole_flag (marks : H.marks) (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    Apart (sp - BitVec.ofNat 64 n, n + (8 + k)) (g + 216#64, 1) := by
  intro x hit other
  have mark := mark_nat f marks
  have at_ := whole_nat f hit deep fits
  have same : x = g + 216#64 := by
    obtain ⟨i, lt, rfl⟩ := other.offset
    obtain rfl : i = 0 := by
      change i < 1 at lt
      omega
    exact BitVec.add_zero _
  subst same
  omega

/-- They are apart from a range that is never written. -/
theorem whole_fixed (fixed : Symbolic.Fixed p.writable r) (deep : n ≤ depth)
    (fits : 8 + k ≤ top) : Apart (sp - BitVec.ofNat 64 n, n + (8 + k)) r := by
  intro x hit other
  have ends := ends f
  have at_ := whole_nat f hit deep fits
  refine fixed x other ?_
  have base := StackArea.below_nat (sp := sp) (k := depth) (by omega)
  have all := f.held.write.2 (x.toNat - (sp.toNat - depth)) (by dsimp only; omega)
  dsimp only at all
  convert all using 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, base, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- Changes below the stack pointer and of the mark have no effect for the caller. -/
theorem effect (marks : H.marks) (low : ∀ x, H.records x → x.toNat < H.floor) (deep : n ≤ depth)
    (h : Changes ((sp - BitVec.ofNat 64 n, n) :: (g + 216#64, 1) :: rs) m heap)
    (records : ∀ x, H.records x → Outside rs x) :
    GoEffect p writerAssert H sp rs 0 m heap := by
  have ends := ends f
  have mark := mark_nat f marks
  have base := StackArea.below_nat (sp := sp) (k := n) (by omega)
  change (sp - BitVec.ofNat 64 n).toNat = _ at base
  have away {x : Word} (out : x.toNat < H.floor ∨ sp.toNat ≤ x.toNat) (rest : Outside rs x) :
      Outside ((sp - BitVec.ofNat 64 n, n) :: (g + 216#64, 1) :: rs) x := by
    intro r mem
    have := x.isLt
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      rw [BitVec.toNat_sub]
      omega
    rcases List.mem_cons.mp mem with rfl | mem
    · dsimp only
      rw [BitVec.toNat_sub]
      omega
    exact rest r mem
  exact .plain (fun x mine => h x (away (.inl (low x mine)) (records x mine)))
    fun x safe off => h x (away safe.high off)

end

end BtcLean.Impl.ISA.X86.HashRanges

import BtcLean.Impl.ISA.GoEffect
import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.Call

/-!
  # The frame of a Go routine and its fixed inputs

  A routine reads code, constants, its arguments and objects of its caller.
  None of them changes while it runs. This module collects them as one set of
  addresses with one reference memory. A routine then needs a single fact
  about each step: the step spares the set.

  Checked claims:
  * Every input keeps its value across an effect that spares the set.
  * A callee gets the same facts about its own frame.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Go's hash functions set the byte at offset 216 of the goroutine `g`. The byte
lies below the stack bound, in the part of memory that the runtime counts as
unused stack, so no routine relies on it. The goroutine is one that may run them. -/
def GoHeap.Marked (p : Permissions) (H : GoHeap) (g : Word) (bound : Nat) : Prop :=
  (H.floor ≤ (g + 216).toNat ∧ (g + 216).toNat < bound) ∧ p.readable (g + 216) ∧
    p.writable (g + 216) ∧ H.routine g

/-- The stack area of a routine, its goroutine and its inputs. -/
structure GoFrame (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (start m : Memory) : Prop where
  /-- The area is available. -/
  held : StackArea.Held p H a
  /-- The frame is aligned. -/
  aligned : a.sp.toNat % 8 = 0
  /-- The runtime knows the area. -/
  used : StackArea.Used H a m
  /-- The stack bound can be read. -/
  guard : (g + 16).toNat % 8 = 0 ∧ Span p.readable (g + 16) 8 ∧ Span I (g + 16) 8
  /-- The stack has room for the stated depth. -/
  bound : (readLE start (g + 16) 8).toNat + a.depth ≤ a.sp.toNat
  /-- The hash functions may set their byte in the goroutine. -/
  mark : H.marks → H.Marked p g (readLE start (g + 16) 8).toNat := by nofun
  /-- The inputs lie outside the area. -/
  off : ∀ x, I x → a.Off x
  /-- The inputs still have their first values. -/
  same : ∀ x, I x → m x = start x
  /-- A runtime call leaves them alone. -/
  safe : ∀ x, I x → H.Safe a.sp m x

namespace GoFrame

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g b len x : Word}
  {I J : Word → Prop} {start m heap : Memory} {rs : List (Word × Nat)} {cost n k d top : Nat}
  {code : Array (BitVec 8)}

/-- An input range reads as it did at the start. -/
theorem read (f : GoFrame p H a g I start m) (span : Span I b n) :
    readLE m b n = readLE start b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b' : BitVec 8 => readLE start b n ||| (b'.zeroExtend 64 <<< (8 * n)))
      (f.same _ (span.2 n (Nat.lt_succ_self n)))

/-- Mapped code stays mapped. -/
theorem mapped (f : GoFrame p H a g I start m) (span : Span I b code.size)
    (image : Mapped b code start) : Mapped b code m :=
  fun i hi => (f.same _ (span.2 i hi)).trans (image i hi)

/-- An input slice keeps its contents. -/
theorem argument (f : GoFrame p H a g I start m) (span : Span I b len.toNat) :
    ShaReply.argument m b len = ShaReply.argument start b len := by
  unfold ShaReply.argument
  congr 1
  funext i
  exact congrArg UInt8.ofBitVec (f.same _ (span.2 i i.isLt))

/-- An effect that spares the inputs keeps the frame. -/
theorem after (f : GoFrame p H a g I start m) (h : GoEffect p C H a.sp rs cost m heap)
    (spare : ∀ x, I x → Outside rs x) : GoFrame p H a g I start heap :=
  { f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown h.grown⟩,
      fun x low high => h.grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (h.kept x (f.safe x mem) (spare x mem)).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown h.grown }

/-- The current memory can serve as the reference. -/
theorem rebase (f : GoFrame p H a g I start m) : GoFrame p H a g I m m :=
  { f with
    bound := by rw [f.read f.guard.2.2]; exact f.bound
    mark := by rw [f.read f.guard.2.2]; exact f.mark
    same := fun _ _ => rfl }

/-- More addresses become inputs. -/
theorem protect (f : GoFrame p H a g I m m) (off : ∀ x, J x → a.Off x)
    (safe : ∀ x, J x → H.Safe a.sp m x) : GoFrame p H a g (fun x => I x ∨ J x) m m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, f.guard.2.2.mono fun _ => .inl⟩
    off := fun x mem => mem.elim (f.off x) (off x)
    same := fun _ _ => rfl
    safe := fun x mem => mem.elim (f.safe x) (safe x) }

/-- The frame of a callee whose base lies `k` bytes lower. -/
theorem callee (f : GoFrame p H a g I start m) (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top)
    (even : k % 8 = 0) : GoFrame p H (a.callee k d top) g I start m := by
  have low := f.held.deep
  have base : (a.callee k d top).sp.toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  have align := f.aligned
  have bound := f.bound
  refine {
    held := f.held.callee deep fits
    aligned := by rw [base]; omega
    used := f.used.callee f.held (by omega) fits
    guard := f.guard
    bound := by rw [base]; change _ + d ≤ _; omega
    mark := f.mark
    off := fun x mem => f.held.off_callee (f.off x mem) deep fits
    same := f.same
    safe := fun x mem => (f.safe x mem).deeper (by rw [base]; omega) }

/-- The same frame with less stack and fewer words above its base. -/
theorem enter (f : GoFrame p H a g I start m) (deep : d ≤ a.depth) (fits : top ≤ a.top) :
    GoFrame p H ⟨a.sp, d, top⟩ g I start m := by
  have h := f.callee (k := 0) (d := d) (top := top) (by omega) (by omega) rfl
  rwa [show a.callee 0 d top = ⟨a.sp, d, top⟩ from
    congrArg (fun b => (⟨b, d, top⟩ : StackArea)) (BitVec.sub_zero _)] at h

/-- The inputs lie outside every range of the frame. -/
theorem spare (f : GoFrame p H a g I start m) {l : Nat} (fits : l + n ≤ a.top) :
    ∀ x, I x → n ≤ (x - (a.sp + word l)).toNat := fun x mem => f.held.off_high (f.off x mem) fits

/-- Two ranges of the frame that do not overlap. -/
theorem clear (f : GoFrame p H a g I start m) {off l : Nat} (gap : l + n ≤ off ∨ off + k ≤ l)
    (fits : off + k ≤ a.top) (inner : l + n ≤ a.top) :
    DisjointRead (a.sp + word l) n (a.sp + word off) k := by
  have low := (f.held.base f.held.write).1
  have bound := a.sp.isLt
  intro i hi
  rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The effect of a callee on its own frame and on other ranges is an effect
of the caller. -/
theorem lift (f : GoFrame p H a g I start m) {qs : List (Word × Nat)} (deep : k ≤ a.depth)
    (h : GoEffect p C H (a.sp - word k) rs cost m heap)
    (cover : ∀ r ∈ rs, Inside r (a.sp - word k, k) ∨ ∃ q ∈ qs, Inside r q) :
    GoEffect p C H a.sp qs cost m heap := by
  have low := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine h.wider (by rw [base]; omega) fun x safe off r mem => ?_
  rcases cover r mem with below | ⟨q, one, inner⟩
  · refine below.outside ?_
    have place := x.isLt
    have bound := a.sp.isLt
    dsimp only
    rw [BitVec.toNat_sub, base]
    rcases safe.high with small | big <;> omega
  exact inner.outside (off q one)

/-- A range of inputs does not meet the frame. -/
theorem apart (f : GoFrame p H a g I start m) (span : Span I b n) {off k : Nat}
    (fits : off + k ≤ a.top) : DisjointRead (a.sp + word off) k b n :=
  f.held.apart (span.mono f.off) fits

/-- A write at the base of the frame spares a range of inputs. -/
theorem text (f : GoFrame p H a g I start m) (span : Span I b n) (fits : k ≤ a.top) :
    DisjointRead a.sp k b n := fun i hi => f.held.off_base (f.off _ (span.2 i hi)) fits

/-- The bytes of the frame are safe from a runtime call. -/
theorem slot (f : GoFrame p H a g I start m) {off k : Nat} (fits : off + k ≤ a.top) :
    Span (H.Safe a.sp m) (a.sp + word off) k := f.used.area.field off k fits

/-- An aligned word of the frame can be read. -/
theorem load (f : GoFrame p H a g I start m) {off : Nat} (fits : off + 8 ≤ a.top)
    (even : off % 8 = 0) : RV64.DataAccess p.readable (a.sp + word off) 8 := by
  refine ⟨?_, f.held.high f.held.read fits⟩
  have align := f.aligned
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- An aligned word of the frame can be written. -/
theorem store (f : GoFrame p H a g I start m) {off : Nat} (fits : off + 8 ≤ a.top)
    (even : off % 8 = 0) : RV64.DataAccess p.writable (a.sp + word off) 8 := by
  refine ⟨?_, f.held.high f.held.write fits⟩
  have align := f.aligned
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- A write to a range of the frame is an effect that costs nothing. -/
theorem own (f : GoFrame p H a g I start m) {l : Nat} (fits : l + n ≤ a.top)
    (mem : ∃ q ∈ rs, Inside (a.sp + word l, n) q)
    (writes : Changes [(a.sp + word l, n)] m heap) : GoEffect p C H a.sp rs 0 m heap := by
  refine .plain (fun x mine => writes x fun r one => ?_) fun x _ off => writes x fun r one => ?_
  · obtain rfl := List.mem_singleton.mp one
    exact f.held.off_high (f.held.records x mine) fits
  obtain rfl := List.mem_singleton.mp one
  obtain ⟨q, inside, inner⟩ := mem
  exact inner.outside (off q inside)

end GoFrame

end BtcLean.Impl.ISA

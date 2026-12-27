import BtcLean.Impl.ISA.GoBumpStrict
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.RV64.WideGo

/-!
  # The ranges of a call of a Go function on RV64

  The proofs about the code of a function name the memory that it uses as a list of ranges
  without common addresses. The proofs about its callers describe the same memory by the stack
  area, the goroutine and the bytes in use. This module goes from one form to the other.

  Checked claims:
  * The stack below the caller, its argument slots, the stack bound and the mark of the
    goroutine are apart.
  * Changes below the stack pointer and of the mark have no effect for the caller.
-/

namespace BtcLean.Impl.ISA.RV64.HashRanges

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic (Shown Owned)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {A : GoBump writerAssert} {I : Word → Prop}
  {start m heap : Memory} {depth top n k : Nat} {sp g src : Word} {r : Word × Nat}
  {rs : List (Word × Nat)}

/-- Two ranges that follow each other in memory are apart. -/
theorem apart_nat {a b : Word} (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat)
    (one : a.toNat + n ≤ 2 ^ 64) (two : b.toNat + k ≤ 2 ^ 64) : Apart (a, n) (b, k) := by
  intro x hit other
  unfold Hits at hit other
  rw [BitVec.toNat_sub] at hit other
  dsimp only at hit other
  have := x.isLt
  omega

section

variable (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)

include f

/-- The stack area ends inside the address space. -/
theorem ends : H.floor + depth ≤ sp.toNat ∧ sp.toNat + top ≤ 2 ^ 64 := by
  have low := f.held.deep
  have high := f.held.write.1
  dsimp only at low high
  rw [StackArea.below_nat (by omega)] at high
  exact ⟨low, by omega⟩

/-- The part of the stack that the function uses. -/
theorem below (deep : n ≤ depth) (even : n % 8 = 0) :
    Owned p.readable p.writable 8 (sp - BitVec.ofNat 64 n, n) := by
  have low := f.held.deep
  have align := f.aligned
  dsimp only at low align
  refine ⟨⟨?_, f.held.low f.held.read deep (Nat.le_add_right _ _)⟩,
    f.held.low f.held.write deep (Nat.le_add_right _ _)⟩
  change (sp - word n).toNat % 8 = 0
  rw [StackArea.below_nat (by omega)]
  omega

/-- The argument slots in the frame of the caller. -/
theorem args (fits : 8 + k ≤ top) : Owned p.readable p.writable 8 (sp + 8#64, k) := by
  have align := f.aligned
  dsimp only at align
  refine ⟨⟨?_, f.held.high f.held.read fits⟩, f.held.high f.held.write fits⟩
  dsimp only
  rw [BitVec.toNat_add]
  change (sp.toNat + 8) % _ % 8 = 0
  omega

/-- The bound of the stack. -/
theorem guard : Shown p.readable 8 (g + 16#64, 8) := ⟨f.guard.1, f.guard.2.1⟩

/-- There is enough stack. -/
theorem room {q : Nat → Word} (at_ : q 2 = sp) (routine : q 27 = g) (deep : n ≤ depth) :
    Wide.Room m q n := by
  have bound := f.bound
  dsimp only at bound
  unfold Wide.Room
  rw [at_, routine, show readLE m (g + 16#64) 8 = readLE start (g + 16) 8 from
    f.read f.guard.2.2]
  omega

/-- The mark lies in the unused stack. -/
theorem mark_nat (marks : H.marks) :
    H.floor ≤ (g + 216#64).toNat ∧ (g + 216#64).toNat + 1 + depth ≤ sp.toNat := by
  have bound := f.bound
  have mark := (f.mark marks).1
  dsimp only at bound
  exact ⟨mark.1, by have := mark.2; change (g + 216).toNat + 1 + depth ≤ _; omega⟩

/-- The mark of the goroutine. -/
theorem flag (marks : H.marks) : Owned p.readable p.writable 1 (g + 216#64, 1) := by
  have mark := f.mark marks
  have one {P : Word → Prop} (h : P (g + 216)) : Span P (g + 216#64) 1 :=
    ⟨(g + 216#64).isLt, fun i lt => by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      exact h⟩
  exact ⟨⟨Nat.mod_one _, one mark.2.1⟩, one mark.2.2.1⟩

/-- The function's part of the stack is apart from everything outside the area. -/
theorem below_apart (off : ∀ x, Hits r x → StackArea.Off ⟨sp, depth, top⟩ x)
    (deep : n ≤ depth) : Apart (sp - BitVec.ofNat 64 n, n) r := by
  intro x hit other
  have away := off x other
  have ends := ends f
  have low := StackArea.below_nat (sp := sp) (k := n) (by omega)
  have base := StackArea.below_nat (sp := sp) (k := depth) (by omega)
  unfold StackArea.Off at away
  change (x - (sp - word n)).toNat < n at hit
  rw [BitVec.toNat_sub] at away hit
  dsimp only at away
  have := x.isLt
  omega

/-- So are the argument slots. -/
theorem args_apart (off : ∀ x, Hits r x → StackArea.Off ⟨sp, depth, top⟩ x)
    (fits : 8 + k ≤ top) : Apart (sp + 8#64, k) r := by
  intro x hit other
  have away := off x other
  have ends := ends f
  have base := StackArea.below_nat (sp := sp) (k := depth) (by omega)
  have slot : (sp + 8#64).toNat = (sp.toNat + 8) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    rfl
  unfold StackArea.Off at away
  change (x - (sp + 8#64)).toNat < k at hit
  rw [BitVec.toNat_sub] at away hit
  dsimp only at away
  have := x.isLt
  omega

/-- The two parts of the stack. -/
theorem below_args (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    Apart (sp - BitVec.ofNat 64 n, n) (sp + 8#64, k) := by
  have ends := ends f
  have low := StackArea.below_nat (sp := sp) (k := n) (by omega)
  change (sp - BitVec.ofNat 64 n).toNat = _ at low
  by_cases some : k = 0
  · subst some
    exact fun _ _ other => absurd other (Nat.not_lt_zero _)
  have slot : (sp + 8#64).toNat = sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 8) % _ = _
    omega
  exact apart_nat (by omega) (by omega) (by omega)

/-- The bound of the stack lies outside the area. -/
theorem guard_off : ∀ x, Hits (g + 16#64, 8) x → StackArea.Off ⟨sp, depth, top⟩ x := by
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact f.off _ (f.guard.2.2.2 i lt)

/-- The mark lies outside the area. -/
theorem flag_apart (marks : H.marks) (deep : n ≤ depth) (fits : 8 + k ≤ top) :
    Apart (sp - BitVec.ofNat 64 n, n) (g + 216#64, 1) ∧ Apart (sp + 8#64, k) (g + 216#64, 1) := by
  have ends := ends f
  have mark := mark_nat f marks
  have low := StackArea.below_nat (sp := sp) (k := n) (by omega)
  change (sp - BitVec.ofNat 64 n).toNat = _ at low
  refine ⟨apart_nat (by omega) (by omega) (by omega), ?_⟩
  by_cases some : k = 0
  · subst some
    exact fun _ hit => absurd hit (Nat.not_lt_zero _)
  have slot : (sp + 8#64).toNat = sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (sp.toNat + 8) % _ = _
    omega
  exact apart_nat (by omega) (by omega) (by omega)

/-- A byte that the caller relies on is not the mark. -/
theorem safe_apart (marks : H.marks)
    (safe : ∀ x, Hits r x → H.Safe sp m x) : Apart r (g + 216#64, 1) := by
  intro x hit other
  have mark := mark_nat f marks
  have at_ : x = g + 216#64 := by
    obtain ⟨i, lt, rfl⟩ := other.offset
    obtain rfl : i = 0 := by
      change i < 1 at lt
      omega
    exact BitVec.add_zero _
  subst at_
  have := (safe _ hit).high
  omega

end

/-- The bound of the stack and the mark. -/
theorem guard_flag : Apart (g + 16#64, 8) (g + 216#64, 1) := by
  refine Apart.mono (s := (g, 24)) ?_ (Part.at_ (s := (g, 24)) 16#64 8 le_rfl)
  exact (Apart.behind 216#64 (by decide) (by decide)).symm

/-- The addresses of a range satisfy what holds of all its bytes. -/
theorem hits_span {P : Word → Prop} (h : Span P src n) : ∀ x, Hits (src, n) x → P x := by
  intro x hit
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact h.2 i lt

/-- Changes below the stack pointer and of the mark have no effect for the caller. -/
theorem effect (f : GoFrame p A.strict ⟨sp, depth, top⟩ g I start m) (marks : A.marks)
    (deep : n ≤ depth)
    (h : Changes ((sp - BitVec.ofNat 64 n, n) :: (g + 216#64, 1) :: rs) m heap)
    (records : ∀ x, A.Record x → Outside rs x) :
    GoEffect p writerAssert A.strict sp rs 0 m heap := by
  have ends := ends f
  have mark := mark_nat f marks
  have low := StackArea.below_nat (sp := sp) (k := n) (by omega)
  change (sp - BitVec.ofNat 64 n).toNat = _ at low
  have floor : A.strict.floor = A.floor := rfl
  have away {x : Word} (out : x.toNat < A.floor ∨ sp.toNat ≤ x.toNat) (rest : Outside rs x) :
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
  refine .plain (fun x mine => h x (away (.inl ?_) (records x mine)))
    fun x safe off => h x (away safe.high off)
  have order := A.order
  have stop := A.stop
  change A.Record x at mine
  unfold GoBump.Record at mine
  omega

end BtcLean.Impl.ISA.RV64.HashRanges

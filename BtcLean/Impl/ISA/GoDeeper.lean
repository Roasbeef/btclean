import BtcLean.Impl.ISA.TaprootSeat

/-!
  # A Go routine in the frame of its callee

  A callee that the proof follows opens its own frame below the frame of its
  caller. The two frames form one area, seen from the lower stack pointer. All
  facts of the caller hold there at shifted offsets, and they come back when
  the callee returns.

  Checked claims:
  * The known words, the changed parts and the objects of the caller survive
    the move in both directions.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The area seen from a base that lies `k` bytes lower. -/
def StackArea.deeper (a : StackArea) (k : Nat) : StackArea :=
  ⟨a.sp - word k, a.depth - k, k + a.top⟩

/-- The ranges at the offsets for the lower base, with the new frame. -/
def lowered (k : Nat) (area : List (Nat × Nat)) : List (Nat × Nat) :=
  (0, k) :: area.map fun r => (k + r.1, r.2)

/-- The known words at the offsets for the lower base. -/
def Fields.lowered (k : Nat) (l : Fields) : Fields := l.map fun q => (k + q.1, q.2.1, q.2.2)

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g o x ptr cap : Word}
  {cost k n off : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {area : List (Nat × Nat)} {msg : List UInt8}

namespace StackArea

/-- Both areas consist of the same bytes. -/
theorem off_deeper (le : k ≤ a.depth) : (a.deeper k).Off x ↔ a.Off x := by
  unfold Off deeper
  dsimp only
  rw [BitVec.sub_sub, word, word, ← BitVec.ofNat_add, show k + (a.depth - k) = a.depth by omega,
    show a.depth - k + (k + a.top) = a.depth + a.top by omega]

/-- An offset of the higher frame as an offset of the lower one. -/
theorem shifted (a : StackArea) (k off : Nat) :
    (a.deeper k).sp + word (k + off) = a.sp + word off := by
  change a.sp - word k + word (k + off) = _
  rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A byte that is safe below the lower base, and that lies outside the area,
is safe below the higher base. -/
theorem Held.safe_higher (held : Held p H a) (le : k ≤ a.depth)
    (safe : H.Safe (a.deeper k).sp m x) (away : a.Off x) : H.Safe a.sp m x := by
  refine ⟨safe.live, safe.user, safe.high.imp_right fun high => ?_⟩
  have low := held.deep
  have gap := held.off_low (k := k) (n := k) away le (by omega)
  have base : (a.sp - word k).toNat = a.sp.toNat - k := below_nat (by omega)
  change (a.sp - word k).toNat ≤ _ at high
  have place := x.isLt
  have bound := a.sp.isLt
  rw [BitVec.toNat_sub, base] at gap
  omega

end StackArea

/-- The frame of the caller, seen from the callee. -/
theorem GoFrame.deeper (f : GoFrame p H a g I start m) (le : k ≤ a.depth) (even : k % 8 = 0) :
    GoFrame p H (a.deeper k) g I start m :=
  f.callee (by omega) le_rfl even

/-- The frame of the callee, seen from the caller. The frame `f` of an earlier
state gives the facts that do not depend on the memory. -/
theorem GoFrame.higher (h : GoFrame p H (a.deeper k) g I start m) (f : GoFrame p H a g I start heap)
    (le : k ≤ a.depth) : GoFrame p H a g I start m := by
  have low := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  have top := (f.held.base f.held.write).1
  refine { f with
    used := ⟨⟨top, fun i hi => ?_⟩, fun x lo hi => ?_⟩
    same := h.same
    safe := fun x mem => f.held.safe_higher le (h.safe x mem) (f.off x mem) }
  · have safe := h.used.area.2 (k + i) (by change k + i < k + a.top; omega)
    have at_ : (a.deeper k).sp + BitVec.ofNat 64 (k + i) = a.sp + BitVec.ofNat 64 i :=
      a.shifted k i
    rw [at_] at safe
    refine ⟨safe.live, safe.user, .inr ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  by_cases below : x.toNat < (a.sp - word k).toNat
  · exact h.used.whole x lo below
  have safe := h.used.area.2 (x.toNat - (a.sp.toNat - k)) (by
    change _ < k + a.top
    rw [base] at below
    omega)
  convert safe.live using 1
  apply BitVec.eq_of_toNat_eq
  change _ = ((a.sp - word k) + BitVec.ofNat 64 _).toNat
  rw [BitVec.toNat_add, base, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- An object of the caller is one of the callee. -/
theorem GoOwned.deeper (h : GoOwned p H a I o n m) (f : GoFrame p H a g I start m)
    (le : k ≤ a.depth) : GoOwned p H (a.deeper k) I o n m := h.callee f (by omega) le_rfl

/-- An object of the callee is one of the caller. -/
theorem GoOwned.higher (h : GoOwned p H (a.deeper k) I o n m) (f : GoFrame p H a g I start heap)
    (le : k ≤ a.depth) : GoOwned p H a I o n m := by
  have off : Span a.Off o n := h.off.mono fun _ h => (StackArea.off_deeper le).mp h
  exact { h with
    safe := ⟨h.safe.1, fun i hi => f.held.safe_higher le (h.safe.2 i hi) (off.2 i hi)⟩
    off := off }

/-- A buffer of the caller is one of the callee. -/
theorem GoBuffer.deeper (h : GoBuffer p H a I first o ptr cap msg m)
    (f : GoFrame p H a g I start m) (le : k ≤ a.depth) :
    GoBuffer p H (a.deeper k) I first o ptr cap msg m :=
  { h with
    head := h.head.deeper f le
    data := h.data.deeper f le }

/-- A buffer of the callee is one of the caller. -/
theorem GoBuffer.higher (h : GoBuffer p H (a.deeper k) I first o ptr cap msg m)
    (f : GoFrame p H a g I start heap) (le : k ≤ a.depth) :
    GoBuffer p H a I first o ptr cap msg m :=
  { h with
    head := h.head.higher f le
    data := h.data.higher f le }

/-- The callee knows the words of the caller's frame and may change the same
parts. -/
theorem GoLocals.deeper (h : GoLocals C p H a g I start first area l cost m) (le : k ≤ a.depth)
    (even : k % 8 = 0) :
    GoLocals C p H (a.deeper k) g I start first (lowered k area) (Fields.lowered k l) cost m where
  frame := h.frame.deeper le even
  effect := { h.effect with
    kept := fun x safe off => by
      have low := h.frame.held.deep
      have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
      have own : k ≤ (x - ((a.deeper k).sp + word 0)).toNat := off _ (.head _)
      rw [show (a.deeper k).sp + word 0 = a.sp - word k from BitVec.add_zero _, BitVec.toNat_sub,
        base] at own
      have bound := a.sp.isLt
      have place := x.isLt
      refine h.effect.kept x ⟨safe.live, safe.user, safe.high.imp_right fun high => ?_⟩
        fun r mem => ?_
      · change (a.sp - word k).toNat ≤ _ at high
        omega
      obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem
      have away := off ((a.deeper k).sp + word (k + r.1), r.2) (.tail _ (List.mem_map.mpr
        ⟨(k + r.1, r.2), List.mem_map_of_mem one, rfl⟩))
      rwa [a.shifted] at away }
  holds q mem := by
    obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
    dsimp only
    rw [a.shifted]
    exact h.holds q one
  inside q mem := by
    obtain ⟨q, one, rfl⟩ := List.mem_map.mp mem
    have := h.inside q one
    change k + q.1 + q.2.1 ≤ k + a.top
    omega
  cached := h.cached

/-- After the return the caller knows the words of its frame. -/
theorem GoLocals.higher
    (h : GoLocals C p H (a.deeper k) g I start first (lowered k area) (Fields.lowered k l) cost m)
    (f : GoFrame p H a g I start heap) (le : k ≤ a.depth) :
    GoLocals C p H a g I start first area l cost m where
  frame := h.frame.higher f le
  effect := by
    have low := f.held.deep
    have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
    refine h.effect.wider (by change (a.sp - word k).toNat ≤ _; omega) fun x safe off r mem => ?_
    obtain ⟨r, one, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_cons.mp one with rfl | one
    · have place := x.isLt
      have bound := a.sp.isLt
      change k ≤ (x - (a.sp - word k + word 0)).toNat
      rw [show a.sp - word k + word 0 = a.sp - word k from BitVec.add_zero _, BitVec.toNat_sub,
        base]
      rcases safe.high with small | big <;> omega
    obtain ⟨q, old, rfl⟩ := List.mem_map.mp one
    dsimp only
    rw [a.shifted]
    exact off _ (List.mem_map_of_mem (f := fun r => (a.sp + word r.1, r.2)) old)
  holds q mem := by
    have at_ := h.holds _ (List.mem_map_of_mem mem)
    dsimp only at at_
    rwa [a.shifted] at at_
  inside q mem := by
    have := h.inside _ (List.mem_map_of_mem mem)
    change k + q.1 + q.2.1 ≤ k + a.top at this
    omega
  cached := h.cached

namespace Taproot.Seat

/-- The state seen from the callee. -/
theorem deeper (h : Seat C p H a g I start area o l cost msg m) (le : k ≤ a.depth)
    (even : k % 8 = 0) :
    Seat C p H (a.deeper k) g I start (lowered k area) o (Fields.lowered k l) cost msg m := by
  obtain ⟨ptr, cap, buffer⟩ := h.buffer
  exact ⟨h.locals.deeper le even, ptr, cap, buffer.deeper h.locals.frame le⟩

/-- The state seen from the caller after the return. -/
theorem higher
    (h : Seat C p H (a.deeper k) g I start (lowered k area) o (Fields.lowered k l) cost msg m)
    (f : GoFrame p H a g I start heap) (le : k ≤ a.depth) :
    Seat C p H a g I start area o l cost msg m := by
  obtain ⟨ptr, cap, buffer⟩ := h.buffer
  exact ⟨h.locals.higher f le, ptr, cap, buffer.higher f le⟩

end Taproot.Seat

end BtcLean.Impl.ISA

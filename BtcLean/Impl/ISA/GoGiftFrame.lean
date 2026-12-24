import BtcLean.Impl.ISA.GoGift
import BtcLean.Impl.ISA.GoOwned

/-!
  # The frame of a Go routine after a gift

  A routine goes on after it gave an object back. Its frame and its inputs are
  still in place, because they do not meet the object.

  Checked claims:
  * The facts of the frame survive a gift.
  * A gift made by a callee is a gift of its caller.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g b o : Word}
  {I J : Word → Prop} {start m heap : Memory} {rs : List (Word × Nat)} {cost n l k : Nat}

/-- An object of the routine and the stack do not overlap. -/
private theorem below (own : GoOwned p H a I o n m) {x : Word} (low : H.floor ≤ x.toNat)
    (high : x.toNat < a.sp.toNat) : n ≤ (x - o).toNat := by
  by_contra! inside
  have safe := own.safe.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at safe
  rcases safe.high with small | big <;> omega

/-- The frame after a gift that spares the inputs. -/
theorem GoFrame.given (f : GoFrame p H a g I start m) (k : GoGift p C H a.sp o n rs cost m heap)
    (own : GoOwned p H a J o n m) (apart : ∀ x, I x → n ≤ (x - o).toNat)
    (spare : ∀ x, I x → Outside rs x) : GoFrame p H a g I start heap := by
  have keep {x : Word} (safe : H.Safe a.sp m x) (off : n ≤ (x - o).toNat) : H.Safe a.sp heap x :=
    ⟨k.live x safe.live off, safe.user, safe.high⟩
  exact { f with
    used := ⟨⟨f.used.area.1, fun i hi => keep (f.used.area.2 i hi) (by
      have gap := (own.frame f (off := 0) (l := a.top) (Nat.zero_add _).le).flip i hi
      rwa [show a.sp + word 0 = a.sp from BitVec.add_zero _] at gap)⟩,
      fun x low high => k.live x (f.used.whole x low high) (below own low high)⟩
    same := fun x mem => (k.kept x (f.safe x mem) (apart x mem) (spare x mem)).trans (f.same x mem)
    safe := fun x mem => keep (f.safe x mem) (apart x mem) }

/-- A read of safe bytes survives a gift that spares them. -/
theorem GoGift.read {sp : Word} (h : GoGift p C H sp o n rs cost m heap)
    (safe : Span (H.Safe sp m) b l) (apart : DisjointRead o n b l) (spare : Clear rs b l) :
    readLE heap b l = readLE m b l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [readLE, readLE, ih ⟨by have := safe.1; omega, fun i hi => safe.2 i (by omega)⟩
      (fun i hi => apart i (by omega)) fun r mem i hi => spare r mem i (by omega)]
    exact congrArg (fun b' : BitVec 8 => readLE m b l ||| (b'.zeroExtend 64 <<< (8 * l)))
      (h.kept _ (safe.2 l (Nat.lt_succ_self l)) (apart l (Nat.lt_succ_self l))
        fun r mem => spare r mem l (Nat.lt_succ_self l))

/-- A gift by a callee that writes only its own frame. -/
theorem GoFrame.liftGift (f : GoFrame p H a g I start m) (deep : k ≤ a.depth)
    (h : GoGift p C H (a.sp - word k) o n [(a.sp - word k, k)] cost m heap) :
    GoGift p C H a.sp o n [] cost m heap := by
  have low := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  refine h.wider (by rw [base]; omega) fun x safe _ r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  have place := x.isLt
  have bound := a.sp.isLt
  dsimp only
  rw [BitVec.toNat_sub, base]
  rcases safe.high with small | big <;> omega

end BtcLean.Impl.ISA

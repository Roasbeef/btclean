import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.Slices

/-!
  # Two calls from the same frame on x86-64

  A CALL stores the return address in the word at the callee's stack pointer.
  If a function makes two calls, then the second CALL overwrites the return
  address of the first one. The contract of the first call does not depend on
  that word, so the proof can put the second address there from the start.

  Checked claims:
  * The result of a call is the same for every value of its return address.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {w err : Word} {j : Job} {v : Visit}
  {m heap : Memory} {res : Except ScriptError ExecState}

/-- A store to the return address leaves the bytes outside the stack area
alone. -/
theorem link_off (held : StackArea.Held p H a) (top : 8 ≤ a.top) :
    ∀ x, a.Off x → storeLE 8 m a.sp w x = m x := by
  refine fun x off => (Changes.store (base := a.sp) (size := 8) (off := 0) (rs := [(a.sp, 8)])
    (.head _) (by decide) (BitVec.add_zero _).symm m w) x fun r mem => ?_
  obtain rfl := List.mem_singleton.mp mem
  exact held.off_base off top

/-- The return address of a call does not matter for its result. -/
theorem After.relink (h : Given j v m) (done : After j v m res err heap) (w : Word) :
    After j v (storeLE 8 m v.a.sp w) res err (storeLE 8 heap v.a.sp w) := by
  have top : 48 ≤ v.a.top := h.area.2.ge
  have held := h.frame.held
  have same (n : Memory) : ∀ x, v.a.Off x → storeLE 8 n v.a.sp w x = n x :=
    link_off held (by omega)
  have live (n : Memory) : j.H.live (storeLE 8 n v.a.sp w) = j.H.live n :=
    (j.H.view n _ fun x mine => same n x (held.records x mine)).1
  have back : j.H.Grown 0 (storeLE 8 m v.a.sp w) m :=
    area_grown held fun x off => (same m x off).symm
  obtain ⟨cost, spent, result⟩ := done
  refine ⟨cost, ⟨by simpa using (back.trans spent.grown).trans (area_grown held (same heap)),
    fun x safe away => ?_⟩, ?_⟩
  · by_cases inside : (x - v.a.sp).toNat < 8
    · have place : x = v.a.sp + BitVec.ofNat 64 (x - v.a.sp).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [place, storeLE_byte _ _ _ inside (by decide), storeLE_byte _ _ _ inside (by decide)]
    · have keep (n : Memory) : storeLE 8 n v.a.sp w x = n x :=
        (Changes.store (base := v.a.sp) (size := 8) (off := 0) (rs := [(v.a.sp, 8)])
          (.head _) (by decide) (BitVec.add_zero _).symm n w) x fun r mem => by
            obtain rfl := List.mem_singleton.mp mem
            exact Nat.le_of_not_lt inside
      rw [keep, keep]
      exact spent.kept x (safe.grown back) away
  cases res with
  | error e => exact result
  | ok new =>
    obtain ⟨nil, J, conds, room, less, fresh, place, holds⟩ := result
    have spare : ∀ x, v.I x →
        Outside (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) x := by
      intro x mem r one
      rcases List.mem_cons.mp one with rfl | one
      · exact held.off_high (h.frame.off x mem) (by change 8 + 40 ≤ v.a.top; omega)
      · exact (h.holds.owned r one).apart x mem
    have frame := joined_frame h.frame spent spare fresh
    exact ⟨nil, J, conds, room, less, by simpa only [live] using fresh, by simpa only [live] using
      place,
      holds.area frame (same heap)⟩

end BtcLean.Impl.ISA.Loop

import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.X86.GoKept
import BtcLean.Impl.ISA.X86.GoPush

/-!
  # Giving an object back during a Go routine on x86-64

  Checked claims:
  * A gift that a callee makes is a gift of its caller.
  * The caller keeps its frame, its inputs and its known words.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A gift by a callee that writes its own frame and listed ranges. -/
theorem GoFrame.raise {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {g o : Word}
    {I : Word → Prop} {start m heap : Memory} {rs qs : List (Word × Nat)} {cost n k : Nat}
    (f : GoFrame p H a g I start m) (deep : k ≤ a.depth)
    (h : GoGift p C H (a.sp - word k) o n rs cost m heap)
    (cover : ∀ r ∈ rs, Inside r (a.sp - word k, k) ∨ ∃ q ∈ qs, Inside r q) :
    GoGift p C H a.sp o n qs cost m heap := by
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

namespace X86

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret base o : Word}
  {depth top d cost more n k : Nat} {I J : Word → Prop} {start first m heap : Memory}
  {l : Fields} {s u : State} {rs qs : List (Word × Nat)} {code : Array (BitVec 8)}

/-- The gift of a callee together with the CALL. -/
theorem Enters.gift (h : Enters base ret sp g m u)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : 8 ≤ depth)
    (e : GoGift p writerAssert H (u.regs 4) o n rs cost u.mem heap)
    (cover : ∀ r ∈ rs, ∃ q ∈ qs, Inside r q) : GoGift p writerAssert H sp o n qs cost m heap := by
  have frame := h.frame f deep
  rw [h.1.stack] at e
  simpa using GoGift.after ((h.hidden f deep).mono (qs := qs) fun _ mem => by cases mem)
    (frame.raise (k := 8) deep e fun r mem => .inr (cover r mem))

/-- The routine after a gift that wrote only the first bytes of its frame. -/
theorem Kept.gifted (h : Kept p H L sp g depth I start first l cost m)
    (e : GoGift p writerAssert H sp o n [(sp, k)] more m heap)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o n m) (avoid : Avoid l [(0, k)] L.top)
    (fits : k ≤ L.top) : Kept p H L sp g depth I start heap l 0 heap := by
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  have low : 0 + k ≤ L.top := by omega
  refine ⟨h.frame.given e own own.apart fun x mine r mem => ?_, .refl, fun q mem => ?_, h.inside⟩
  · obtain rfl := List.mem_singleton.mp mem
    have := h.frame.spare low x mine
    rwa [zero] at this
  refine (e.read (h.frame.slot (h.inside q mem)) (own.frame h.frame (h.inside q mem)).flip
    fun r one => ?_).trans (h.holds q mem)
  obtain rfl := List.mem_singleton.mp one
  have := h.frame.clear ((avoid q mem).2 _ (.head _)).2 (h.inside q mem) low
  rwa [zero] at this

/-- The gift of a routine as its caller sees it. -/
theorem GoEnter.gave (e : GoEnter p H depth (8 + L.args) base code J start s)
    (h : GoGift p writerAssert H (s.regs 4 - word L.frame) o n
      (L.area (s.regs 4 - word L.frame)) cost s.mem m) (deep : L.frame ≤ depth) :
    GoGift p writerAssert H (s.regs 4) o n [(s.regs 4 + 8, L.args)] cost s.mem m := by
  refine e.frame.raise (k := L.frame) deep h fun r mem => ?_
  simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl (.refl _)
  refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact .refl _

end X86

end BtcLean.Impl.ISA

import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Frame
import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Site
import BtcLean.Impl.ISA.X86.Chain.Reject

/-!
  # The rejection of `CheckBlockHeader` in Core on x86-64

  Checked claims:
  * `leads_reject`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags} {post : State → Prop}

/-- The ranges that a rejection may change. -/
abbrev places (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 72), (r 4 - 152#64, 32), (r 4 - 120#64, 32), below (r 4 - 152#64)]

private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551464#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551456#64) v) := by region

/-- The registers `w` and the memory `out` behind the calls of a rejection, which
started with the memory `heap`. -/
private abbrev Rest (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (heap : Memory)
    (c : Nat) (ts : List Text) (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 + 18446744073709551464#64 ∧ (w 3).setWidth 8 = 0#8 ∧ Keeps [14, 15] w r ∧ Forward w ∧
    Linked p CoreHeaderAMD64.image out ∧ Later (user p) heap out ∧
    Settled H (places r) (r 6) 4#64 c ts heap out

section
variable {mid : Memory} {w : Nat → Word} {c : Nat} {x y : Text} (host : Host p lib fs)
  (cover : HeaderCover p lib H)
  (desk : Desk (user p) H (places r) (r 4 + 18446744073709551464#64) (r 6)
    (r 4 + 18446744073709551496#64) (r 4 + 18446744073709551464#64) heap)
  (next : ∀ w g out, Rest p H r heap c [] w out →
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 35#64, w, g, out, fs⟩ post)

include host cover desk next

set_option maxRecDepth 65536 in
/-- The block of the message goes back. -/
private theorem dropMessage (rest : Rest p H r heap c [x] w mid)
    (x1 : x.at_ = r 4 + 18446744073709551496#64) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 254#64, w, g, mid, fs⟩ post := by
  obtain ⟨w4, w3, kept, forward, header, later, now⟩ := rest
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551464#64 - 4272#64, 4272) :=
    desk.stack
  have object : Owned (reads p) (writes p) 8 (r 4 + 18446744073709551496#64, 32) := desk.one
  have code' := header .checkBlockHeader
  rcases texts.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [x1] at ptr
    x_run code' 35
    refine next _ _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp)⟩
  · rw [x1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551512#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 35
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 35
    x_heap (leads_dropBlock (old := mid) (sp := r 4 + 18446744073709551464#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := stack)) with q out same keeps step
    have code' := header .checkBlockHeader
    x_run code' 35
    exact next _ _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := []) desk step (by simp)⟩

set_option maxRecDepth 65536 in
/-- The block of the reason goes back. -/
private theorem dropReason (rest : Rest p H r heap c [y, x] w mid)
    (x1 : x.at_ = r 4 + 18446744073709551496#64) (y1 : y.at_ = r 4 + 18446744073709551464#64) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 226#64, w, g, mid, fs⟩ post := by
  have next := fun w g mid => dropMessage (w := w) (g := g) (mid := mid) (x := x) host cover desk
    next
  obtain ⟨w4, w3, kept, forward, header, later, now⟩ := rest
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551464#64 - 4272#64, 4272) :=
    desk.stack
  have object : Owned (reads p) (writes p) 8 (r 4 + 18446744073709551464#64, 32) := desk.two
  have off : ∀ u ∈ [] ++ [x], Apart (below (r 4 + 18446744073709551464#64)) (u.at_, 32) := by
    simpa [x1] using desk.oneGap
  have code' := header .checkBlockHeader
  rcases texts.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [y1] at ptr
    x_run code' 254
    exact next _ _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := [x]) desk (by rw [none]; exact .refl) off⟩ x1
  · rw [y1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551480#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 254
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 254
    x_heap (leads_dropBlock (old := mid) (sp := r 4 + 18446744073709551464#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := stack)) with q out same keeps step
    exact next _ _ _ ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := [x]) desk step off⟩ x1

end

set_option maxRecDepth 65536 in
/-- The rejection. -/
theorem leads_reject (host : Host p lib fs) (cover : HeaderCover p lib H)
    (text : Linked p CoreBlockAMD64.image heap) (frame : Frame p fs r m u heap)
    (low : (u 3).setWidth 8 = 0#8) (u5 : u 5 = r 6)
    (desk : Desk (user p) H (places r) (r 4 - 152#64) (r 6) (r 4 - 120#64) (r 4 - 152#64) heap)
    (fresh : FreshState (user p) H (r 6) heap)
    (texts : Literals p coreAMD64HeaderTextsBase coreAMD64HeaderTexts heap)
    (room : ∃ k, H.room heap (k + 4)) (slots : H.Owned heap (r 4 - 56#64) 64)
    (gap : Apart (r 6, 72) (r 4 - 56#64, 64))
    (next : ∀ v g out, Frame p fs r m v out → (v 3).setWidth 8 = 0#8 →
      Since H [] (places r) 4 heap out → RejectedState (user p) H (r 6) 4#64 heap out →
      ShortState (r 6) out →
      Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 35#64, v, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 144#64, u, g, heap, fs⟩ post := by
  have start : Texts (user p) H (places r) 0 [] heap heap := .start .refl
  have one := texts.text 0 20 (by decide) (b := 0xc1687f#64) rfl (by decide) (by decide)
  have two := texts.text 21 9 (by decide) (b := 0xc16894#64) rfl (by decide) (by decide)
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := id host
  obtain ⟨header, u4, kept, forward, link, s13, s12, s5, s3, sg⟩ := frame
  simp only [subLiteral] at desk
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551464#64 - 4272#64, 4272) :=
    desk.stack
  have later : Later (user p) heap heap := .refl
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
  have code' := header .checkBlockHeader
  x_run code'
  x_heap (leads_firstText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := start)
    (texts := cover.texts) (text := one) (small := by decide)
    (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := header .checkBlockHeader
  x_run code'
  x_heap (leads_secondText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now)
    (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
    (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := header .checkBlockHeader
  x_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 4#64) (by decide))
  have before := fresh.message
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  x_heap (leads_copyOne host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now)
    (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
     (mem := .head _) (small := by omega) (empty := reason)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have kept := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
  have code' := header .checkBlockHeader
  x_run code'
  x_heap (leads_copyTwo host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now)
    (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
     (mem := .tail _ (.head _)) (small := by omega)
    (empty := message) (room := now.texts.room room 1 (by decide)))
    with q out same keeps ⟨step, v, v1, vs, now⟩
  have mode := now.mode
  have code' := header .checkBlockHeader
  x_run code' 226
  have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
    (stored _ (v := 1#64) (by decide))
  x_run code' 226
  refine dropReason host cover desk (fun w g fin rest => ?_) ⟨by x_fact, by x_fact, by x_keeps,
    by x_fact, by x_fact, by x_fact, now⟩ x1 y1
  obtain ⟨w4, w3, kept, forward, header, later, done⟩ := rest
  obtain ⟨since, rejected, short⟩ := done.finish
  have slots := since.copy slots (by
    simpa using ⟨gap, by region, by region, by region⟩)
  have still := fixed_copy (p := user p) later guardFixed
  refine next _ _ _ ?_ w3 since rejected short
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain.CheckHeader

import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.RootFrame

/-!
  # The rejections of CheckMerkleRoot in Core on x86-64

  The function rejects a block if the root differs from the header or if the list of
  transactions has equal pairs. The first rejection returns the blocks of its strings with code
  of the function, the second one with calls.

  Checked claims:
  * `rootDiffers`, `rootMutated`: the rejections record the code `BLOCK_MUTATED` in the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Desk FreshState Later RejectedState ShortState Since Text Texts
  below)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m mid heap : Memory}
  {r u : Nat → Word} {g : Flags} {c : Nat} {x y : Text}

private theorem stores (a : Word) {v : Word} : Changes [(a, 4)] m (storeLE 4 m a v) := by region

private theorem stored (a : Word) {v : Word} (small : (v.setWidth 32).setWidth 64 = v) :
    readLE (storeLE 4 m a v) a 4 = v := by
  x_fact
  rw [BitVec.ushiftRight_zero, small]

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551448#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551440#64) v) := by region

/-- The registers and the memory after the state has the verdict. The strings `ts` still exist. -/
def RootTold (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory) (c : Nat)
    (ts : List Text) (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 + 18446744073709551448#64 ∧ w 12 = 0#64 ∧ Keeps [14, 15] w r ∧ Forward w ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Settled H (rootPlaces r) (r 6) 5#64 c ts m out

/-- The rejection is complete. -/
def RootRejected (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  w 4 = r 4 - 168#64 ∧ w 12 = 0#64 ∧ Keeps [14, 15] w r ∧ Forward w ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Since H [] (rootPlaces r) 4 m out ∧ RejectedState (user p) H (r 6) 5#64 m out ∧
    ShortState (r 6) out

section
variable (host : Host p lib fs) (cover : RootCheckCover p lib H)
  (desk : Desk (user p) H (rootPlaces r) (r 4 + 18446744073709551448#64) (r 6)
    (r 4 + 18446744073709551528#64) (r 4 + 18446744073709551496#64) m)

include host cover desk

set_option maxRecDepth 65536 in
/-- The block of the message goes back. -/
private theorem dropMessage (rest : RootTold p H r m c [x] u mid)
    (x1 : x.at_ = r 4 + 18446744073709551528#64) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 275#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 45#64) fs (RootTold p H r m c [])) := by
  obtain ⟨u4, u12, kept, df, code, later, now⟩ := rest
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551448#64 - 4272#64, 4272) :=
    desk.stack
  have object : Owned (reads p) (writes p) 8 (r 4 + 18446744073709551528#64, 32) := desk.one
  have code' := code .checkMerkleRoot
  rcases texts.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [x1] at ptr
    x_run code' 45
    exact reached ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp)⟩
  · rw [x1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551544#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 45
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 45
    x_heap (leads_dropBlock (old := mid) (sp := r 4 + 18446744073709551448#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := stack)) with q out same keeps step
    have code' := code .checkMerkleRoot
    x_run code' 45
    exact reached ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := []) desk step (by simp)⟩

set_option maxRecDepth 65536 in
/-- The block of the reason goes back. -/
private theorem dropReason (rest : RootTold p H r m c [y, x] u mid)
    (x1 : x.at_ = r 4 + 18446744073709551528#64) (y1 : y.at_ = r 4 + 18446744073709551496#64) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 246#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 275#64) fs (RootTold p H r m c [x])) := by
  obtain ⟨u4, u12, kept, df, code, later, now⟩ := rest
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551448#64 - 4272#64, 4272) :=
    desk.stack
  have object : Owned (reads p) (writes p) 8 (r 4 + 18446744073709551496#64, 32) := desk.two
  have off : ∀ u ∈ [] ++ [x], Apart (below (r 4 + 18446744073709551448#64)) (u.at_, 32) := by
    simpa [x1] using desk.oneGap
  have code' := code .checkMerkleRoot
  rcases texts.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [y1] at ptr
    x_run code' 275
    exact reached ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := [x]) desk (by rw [none]; exact .refl) off⟩
  · rw [y1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551512#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 275
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 275
    x_heap (leads_dropBlock (old := mid) (sp := r 4 + 18446744073709551448#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := stack)) with q out same keeps step
    exact reached ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact,
      now.pop (us := []) (vs := [x]) desk step off⟩

set_option maxRecDepth 65536 in
/-- The strings of the second rejection go back with calls. -/
private theorem dropBoth (rest : RootTold p H r m c [y, x] u mid)
    (x1 : x.at_ = r 4 + 18446744073709551528#64) (y1 : y.at_ = r 4 + 18446744073709551496#64)
    (u3 : u 3 = r 4 + 18446744073709551528#64) (u13 : u 13 = r 4 + 18446744073709551496#64) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 420#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 45#64) fs (RootTold p H r m c [])) := by
  obtain ⟨u4, u12, kept, df, code, later, now⟩ := rest
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551448#64 - 4272#64, 4272) :=
    desk.stack
  have code' := code .checkMerkleRoot
  x_run code'
  x_heap (leads_dropText (old := mid) (sp := r 4 + 18446744073709551448#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
    with q out same keeps step
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have code' := code .checkMerkleRoot
  x_run code'
  x_heap (leads_dropText (old := out) (sp := r 4 + 18446744073709551448#64) host code
    cover.heaps (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
    with q fin same keeps step
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .checkMerkleRoot
  x_run code' 45
  exact reached ⟨by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact, now⟩

end

set_option hygiene false in
/-- One rejection up to the return of the strings. The arguments are the offsets and the
lengths of the message and of the reason, the addresses of both and the offset of the code
after it. -/
macro "root_told " o1:num n1:num a1:num o2:num n2:num a2:num t:num : tactic => `(tactic|
  (have start : Texts (user p) H (rootPlaces r) 0 [] m m := .start .refl
   have one := texts.text $o1 $n1 (by decide) (b := BitVec.ofNat 64 $a1) rfl (by decide) (by decide)
   have two := texts.text $o2 $n2 (by decide) (b := BitVec.ofNat 64 $a2) rfl (by decide) (by decide)
   obtain ⟨guard, guardFixed, keep, bytes, _⟩ := id host
   obtain ⟨u4, u5, u12, kept, df⟩ := regs
   simp only [subLiteral] at desk
   have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551448#64 - 4272#64, 4272) :=
     desk.stack
   have later : Later (user p) m m := .refl
   have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
   have code' := code .checkMerkleRoot
   x_run code'
   x_heap (leads_firstText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := start) (texts := cover.texts) (text := one) (small := by decide)
     (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
   have code' := code .checkMerkleRoot
   x_run code'
   x_heap (leads_secondText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
     (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
   have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
   have code' := code .checkMerkleRoot
   x_run code'
   obtain ⟨now, reason, message⟩ :=
     desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 5#64) (by decide))
   have before := fresh.message
   have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
   x_heap (leads_copyOne host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
     (mem := .head _) (small := by omega) (empty := reason)
     (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
   have hold := step.copy taken (by
     simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
   have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
   have code' := code .checkMerkleRoot
   x_run code'
   x_heap (leads_copyTwo host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
     (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
     (mem := .tail _ (.head _)) (small := by omega)
     (empty := message) (room := now.texts.room room 1 (by decide)))
     with q out same keeps ⟨step, v, v1, vs, now⟩
   have mode := now.mode
   have code' := code .checkMerkleRoot
   x_run code' $t
   have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
     (stored _ (v := 1#64) (by decide))
   x_run code' $t))

set_option maxRecDepth 65536 in
/-- The root differs from the header. -/
theorem rootDiffers (host : Host p lib fs) (cover : RootCheckCover p lib H)
    (code : Linked p CoreBlockAMD64.image m)
    (desk : Desk (user p) H (rootPlaces r) (r 4 - 168#64) (r 6) (r 4 - 88#64) (r 4 - 120#64) m)
    (fresh : FreshState (user p) H (r 6) m)
    (texts : Literals p coreAMD64RootTextsBase coreAMD64RootTexts m)
    (room : ∃ k, H.room m (k + 4)) (regs : RootCheckRegs r u) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 162#64, u, g, m, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 45#64) fs (RootRejected p H r m)) := by
  root_told 0 23 0xc1689e 24 15 0xc168b6 246
  refine from_there (dropReason (x := x) host cover desk ⟨by x_fact, by x_fact, by x_keeps,
    by x_fact, by x_fact, by x_fact, now⟩ x1 y1) fun w g out rest => ?_
  refine from_there (dropMessage host cover desk rest x1) fun w g out rest => ?_
  obtain ⟨w4, w12, kept, df, code, later, now⟩ := rest
  exact reached ⟨w4.trans (by x_fact), w12, kept, df, code, later, now.finish⟩

set_option maxRecDepth 65536 in
/-- The list of transactions has equal pairs. -/
theorem rootMutated (host : Host p lib fs) (cover : RootCheckCover p lib H)
    (code : Linked p CoreBlockAMD64.image m)
    (desk : Desk (user p) H (rootPlaces r) (r 4 - 168#64) (r 6) (r 4 - 88#64) (r 4 - 120#64) m)
    (fresh : FreshState (user p) H (r 6) m)
    (texts : Literals p coreAMD64RootTextsBase coreAMD64RootTexts m)
    (room : ∃ k, H.room m (k + 4)) (regs : RootCheckRegs r u) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 336#64, u, g, m, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 45#64) fs (RootRejected p H r m)) := by
  root_told 40 21 0xc168c6 62 18 0xc168dc 420
  refine from_there (dropBoth (x := x) host cover desk ⟨by x_fact, by x_fact, by x_keeps,
    by x_fact, by x_fact, by x_fact, now⟩ x1 y1 (by x_fact) (by x_fact)) fun w g out rest => ?_
  obtain ⟨w4, w12, kept, df, code, later, now⟩ := rest
  exact reached ⟨w4.trans (by x_fact), w12, kept, df, code, later, now.finish⟩

end BtcLean.Impl.ISA.X86.Chain

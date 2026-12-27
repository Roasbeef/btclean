import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Refused
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Reject

/-!
  # The end of the rejections of CheckWitnessMalleation of Core on x86-64

  Each rejection returns the two strings and comes to the common end with the result false. The
  first rejection returns the block of its message with code of the function.

  Checked claims:
  * `refused`: each rejection records the code `BLOCK_MUTATED` in the state and comes to the
    common end.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Desk Later Text below taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Fault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m mid : Memory}
  {r u : Nat → Word} {g : Flags} {f : Fault}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551288#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551280#64) v) := by region

/-- The end of a rejection. -/
private theorem complete {w : Nat → Word} (told : Told p H r m 7 [] w mid) (w0 : w 0 = 0#64) :
    Refused p H r m w mid := by
  obtain ⟨w4, df, code, later, now⟩ := told
  exact ⟨w4, w0, df, code, later, now.finish.1, now.finish.2.1⟩

section
variable (host : Host p lib fs) (cover : WitnessCover p lib H)
  (desk : Desk (user p) H (lower r) (r 4 - 328#64) (r 2) (r 4 - messageSlot f)
    (r 4 - reasonSlot f) m)

set_option hygiene false in
/-- The string `y` goes back with a call. -/
local macro "drop_reason " : tactic => `(tactic|
  (have ⟨_, _, _, _, _, _, texts⟩ := now.1
   have code' := code .checkWitnessMalleation
   x_run code'
   x_heap (leads_dropText (sp := r 4 + 18446744073709551288#64) host code cover.heaps
     (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
     (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
     with q out same keeps step))

set_option hygiene false in
/-- The string `x` goes back with a call. -/
local macro "drop_message " : tactic => `(tactic|
  (have ⟨_, _, _, _, _, _, texts⟩ := now.1
   have code' := code .checkWitnessMalleation
   x_run code'
   x_heap (leads_dropText (sp := r 4 + 18446744073709551288#64) host code cover.heaps
     (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
     (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
     with q fin same keeps step))

include host cover desk

set_option maxRecDepth 65536 in
/-- The strings of the first rejection. -/
private theorem dropped_unexpected (at_ : f = .unexpected) (both : Both p H f r m u mid) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 363#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 402#64) fs (Refused p H r m)) := by
  subst at_
  obtain ⟨x, y, x1, y1, ⟨u5, u12⟩, u4, df, code, later, now⟩ := both
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  simp only [messageSlot, reasonSlot, subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551288#64 - 4272#64, 4272) :=
    desk.stack
  drop_reason
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have object : Owned (reads p) (writes p) 8 (r 4 + 18446744073709551368#64, 32) := desk.one
  have code' := code .checkWitnessMalleation
  rcases texts.shape (x := x) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [x1] at ptr
    x_run code' 402
    x_run code' 402
    exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption,
      now.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp)⟩
      (by x_fact))
  · rw [x1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551384#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 402
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 402
    x_heap (leads_dropBlock (old := out) (sp := r 4 + 18446744073709551288#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := stack)) with q fin same keeps step
    have code' := code .checkWitnessMalleation
    x_run code' 402
    exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption,
      now.pop (us := []) (vs := []) desk step (by simp)⟩ (by x_fact))

set_option maxRecDepth 65536 in
/-- The strings of the second rejection. -/
private theorem dropped_nonce (at_ : f = .nonce) (both : Both p H f r m u mid) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 590#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 402#64) fs (Refused p H r m)) := by
  subst at_
  obtain ⟨x, y, x1, y1, ⟨u5, u12⟩, u4, df, code, later, now⟩ := both
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  simp only [messageSlot, reasonSlot, subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551288#64 - 4272#64, 4272) :=
    desk.stack
  drop_reason
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  drop_message
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .checkWitnessMalleation
  x_run code' 402
  exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption, now⟩
    (by x_fact))

set_option maxRecDepth 65536 in
/-- The strings of the third rejection. The result is on the stack during the calls. -/
private theorem dropped_mismatch (at_ : f = .mismatch)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16728#64, 16728))
    (taken : H.Owned m (r 4 - 16728#64) 16736) (gap : Apart (r 4 - 16728#64, 16736) (r 2, 72))
    (u0 : u 0 = 0#64) (both : Both p H f r m u mid) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 909#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 402#64) fs (Refused p H r m)) := by
  subst at_
  obtain ⟨x, y, x1, y1, ⟨u5, u12⟩, u4, df, code, later, now⟩ := both
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have mine : H.Owned m (r 4 - 313#64) 1 :=
    taken_part taken (by region)
  have low : Apart (below (r 4 - 328#64)) (r 4 - 313#64, 1) := by
    unfold below
    region
  have cell : Owned (reads p) (writes p) 1 (r 4 - 313#64, 1) := by region
  have off : Apart (r 4 - 313#64, 1) (r 4 - 280#64, 32) ∧
      Apart (r 4 - 313#64, 1) (r 4 - 248#64, 32) := ⟨by region, by region⟩
  have code' := code .checkWitnessMalleation
  x_run code' 916
  refine leads_pause (known := fun out => Settled H (lower r) (r 2) 5#64 7 [y, x] m out ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    readLE out (r 4 - 313#64) 1 = 0#64) ⟨record_store now (d := r 4 - 313#64) (k := 1)
      (by region) mine ⟨(r 4 - 16728#64, 16664), by simp, by region⟩ (gap.mono (by region))
      (by simpa [x1, y1] using ⟨off.2, off.1⟩), by assumption, by assumption, by
        x_fact
        rfl⟩ ?_
  clear code' code later now
  rintro mid ⟨now, code, later, spot⟩
  simp only [messageSlot, reasonSlot, subLiteral] at desk x1 y1 low mine cell
  clear stack
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551288#64 - 4272#64, 4272) :=
    desk.stack
  drop_reason
  have copy := drop_copy texts (by simp) step mine low
  have spot : readLE out (r 4 + 18446744073709551303#64) 1 = 0#64 := by x_fact
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  drop_message
  have copy := drop_copy texts (by simp) step mine low
  have spot : readLE fin (r 4 + 18446744073709551303#64) 1 = 0#64 := by x_fact
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .checkWitnessMalleation
  x_run code' 402
  exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption, now⟩ (by x_fact))

end

/-- Each rejection comes to the common end. -/
theorem refused (host : Host p lib fs) (cover : WitnessCover p lib H) (h : Refusing p H r u m)
    (f : Fault) :
    Leads p lib ⟨faultBase f, u, g, m, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 402#64) fs (Refused p H r m)) := by
  have desk := h.places f
  cases f
  case unexpected =>
    exact from_there (recorded_unexpected host cover h) fun w g out both =>
      dropped_unexpected host cover desk rfl both
  case nonce =>
    exact from_there (recorded_nonce host cover h) fun w g out both =>
      dropped_nonce host cover desk rfl both
  case mismatch =>
    exact from_there (recorded_mismatch host cover h) fun w g out ⟨w0, both⟩ =>
      dropped_mismatch host cover desk rfl h.stack h.stackTaken h.stateGap w0 both

end BtcLean.Impl.ISA.X86.Chain.CheckWitness

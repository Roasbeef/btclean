import BtcLean.Impl.ISA.X86.Chain.ContextHeader.RejectEnd

/-!
  # The rejection of wrong difficulty bits in Core on x86-64

  The compiler inlined all calls of this rejection except for the constructor
  and the assignment of the strings.

  Checked claims:
  * `leads_rejectBits`: the state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Reached reached
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a code : Word} {x last : BlockHeader} {rest : Branch} {m0 m heap : Memory}
  {r u w : Nat → Word} {g : Flags} {shows : Nat → Prop} {y z : Text} {c : Nat}

section
variable (host : Host p lib fs) (cover : Cover p lib H shows)
  (site : Site p H P a x last rest r m)

include host cover site

set_option maxRecDepth 65536 in
/-- The block of the message goes back. -/
private theorem dropMessage (linked : HeaderCode p heap) (now : Rest r w)
    (record : Settled H (places r) (r 6) code c [z] m heap)
    (z1 : z.at_ = r 4 + 18446744073709551176#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 707#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs (Ended p H r code c m)) := by
  have desk := site.high
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  obtain ⟨w4, w5, df⟩ := now
  simp only [subLiteral] at desk
  have ⟨_, _, _, _, _, _, texts⟩ := record.1
  have code' := linked.header .contextualCheckBlockHeader
  rcases texts.shape (x := z) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [z1] at ptr
    x_run code' 744
    x_run code' 744
    exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩,
      record.pop (us := []) (vs := []) desk (by rw [none]; exact .refl) (by simp)⟩
  · rw [z1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551192#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 744
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 744
    x_heap (leads_dropBlock (old := heap) (sp := r 4 + 18446744073709550808#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := desk.stack)) with q out same keeps step
    have code' := linked.header .contextualCheckBlockHeader
    x_run code' 744
    exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩,
      record.pop (us := []) (vs := []) desk step (by simp)⟩

set_option maxRecDepth 65536 in
/-- The block of the reason goes back. -/
private theorem dropReason (linked : HeaderCode p heap) (now : Rest r w)
    (record : Settled H (places r) (r 6) code c [y, z] m heap)
    (y1 : y.at_ = r 4 + 18446744073709551080#64) (z1 : z.at_ = r 4 + 18446744073709551176#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 672#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs (Ended p H r code c m)) := by
  have next := fun heap w g => dropMessage (code := code) (c := c) (heap := heap) (w := w) (g := g)
    (z := z) host cover site
  have desk := site.high
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  obtain ⟨w4, w5, df⟩ := now
  simp only [subLiteral] at desk
  have ⟨_, _, _, _, _, _, texts⟩ := record.1
  have off : ∀ u ∈ [] ++ [z], Apart (below (r 4 + 18446744073709550808#64)) (u.at_, 32) := by
    simpa [z1] using desk.oneGap
  have code' := linked.header .contextualCheckBlockHeader
  rcases texts.shape (x := y) (by simp) with ⟨none, ptr⟩ | ⟨d, cap, one, ptr, ne, size, small, live⟩
  · rw [y1] at ptr
    x_run code' 707
    exact next _ _ _ linked ⟨by x_fact, by x_fact, by x_fact⟩
      (record.pop (us := []) (vs := [z]) desk (by rw [none]; exact .refl) off) z1
  · rw [y1] at ptr ne size
    have some : d ≠ r 4 + 18446744073709551096#64 := fun eq => ne (by rw [eq]; bv_omega)
    x_run code' 707
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 707
    x_heap (leads_dropBlock (old := heap) (sp := r 4 + 18446744073709550808#64) (cap := cap)
      cover.heaps (w4 := by x_fact) (push := slot) (stackTaken := texts.step.owned desk.stackTaken)
      (one := one) (live := live) (small := small) (stack := desk.stack)) with q out same keeps step
    exact next _ _ _ linked ⟨by x_fact, by x_fact, by x_fact⟩
      (record.pop (us := []) (vs := [z]) desk step off) z1

end

set_option maxRecDepth 65536 in
/-- The rejection. -/
theorem leads_rejectBits (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (frame : Frame p fs r m0 u m) (u3 : u 3 = r 6)
    (room : ∃ k, H.room m (k + 10)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 576#64, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs
        (Refused p fs H r m0 4#64 m)) := by
  have start : Texts (user p) H (places r) 0 [] m m := .start .refl
  have desk := site.high
  have fresh := site.state
  have room : ∃ k, H.room m (k + 4) := room.imp fun k all => room_fewer (n := 6) all
  obtain ⟨linked, u4, u5, df, _, _, _, _, _, _, _, _⟩ := id frame
  have one := site.reasons.text 0 23 (by decide) (b := 0xc16b7e#64) rfl (by decide) (by decide)
  have two := site.reasons.text 24 12 (by decide) (b := 0xc16b96#64) rfl (by decide) (by decide)
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have state : Owned (reads p) (writes p) 8 (r 6, 72) := desk.state
  have later : Frozen (user p) m m := .refl
  simp only [subLiteral] at desk
  have text := linked.text
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_firstText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := start) (texts := cover.texts) (text := one) (small := by decide)
    (room := start.room room 1 (by decide))) with q out same keeps ⟨step, x, x1, xs, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateOne.symm, desk.stateGap⟩)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  have still : Since H [] [(r 4 + 18446744073709550832#64, 8)] 0 out
      (storeLE 8 out (r 4 + 18446744073709550832#64) (r 4 + 18446744073709551080#64)) :=
    .changes (by region) (by
      simpa using now.step.owned (taken_part site.stackTaken (by region)))
  have now := now.quiet still (by simpa using .inr (by region)) (by simpa [x1] using by region)
  have fresh := fresh.since still (by
    simpa using site.stateGap.mono (show Part (r 4 + 18446744073709550832#64, 8) _ by region))
  x_heap (leads_secondText host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
    (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  obtain ⟨now, reason, message⟩ :=
    desk.stored now x1 y1 fresh (stores (r 6 + 4#64)) (stored _ (v := 4#64) (by decide))
  have before := fresh.message
  have taken := (now.texts.step.owned desk.stateTaken).field 40 8 (by decide)
  x_heap (leads_copyOne host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (t := y) (w6 := by simp only [↓readPut, y1])
    (mem := .head _) (small := by omega) (empty := reason)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, u, u1, us, now⟩
  have kept := step.copy taken (by simpa using ⟨by region, desk.stateGap.mono_right (by region)⟩)
  have message : readLE out (r 6 + 40#64) 8 = r 6 + 56#64 := by x_fact
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  x_heap (leads_copyTwo host text cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (y1 := y1) (u1 := u1) (t := x) (w6 := by simp only [↓readPut, x1])
    (mem := .tail _ (.head _)) (small := by omega) (empty := message)
    (room := now.texts.room room 1 (by decide))) with q out same keeps ⟨step, v, v1, vs, now⟩
  have mode := now.mode
  have code' := linked.header .contextualCheckBlockHeader
  x_run code' 672
  have now := settled desk now x1 y1 u1 v1 (by omega) (stores (r 6))
    (stored _ (v := 1#64) (by decide))
  x_run code' 672
  refine (dropReason host cover site linked ⟨by x_fact, by x_fact, by x_fact⟩ now y1 x1).frozen
    keep |>.mono ?_
  rintro ⟨_, w, _, fin, _⟩ ⟨⟨rfl, rfl, w0, rest, done⟩, same⟩
  exact ⟨rfl, rfl, refused host site frame (later.frozen same) done (by decide) w0 rest⟩

end BtcLean.Impl.ISA.X86.Chain.ContextHeader

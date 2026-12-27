import BtcLean.Impl.ISA.X86.Chain.CheckWitness.WitnessCover
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Closing
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Halted
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeavyMessage
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refused
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Site

/-!
  # The rejection of a heavy block in ContextualCheckBlock of Core on x86-64

  With the message on the stack, the program builds the reason, records both strings in the state
  and returns them.

  Checked claims:
  * `Closing.heavy`: a block over the weight limit gets the code `BLOCK_CONSENSUS`, and the
    program comes to the common end with the result false.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Desk Later RejectedState StreamModel Text Texts below
  taken_part)
open CheckWitness (WitnessCover turned)
open Invalid (Deep)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {fs a : Word} {m mid heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block}
  {P : ChainParams} {rest : Branch} {c : Nat} {post : State → Prop}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709550808#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709550800#64) v) := by region

/-- The state has the verdict, and the message `x` and the reason `y` still exist. -/
private def HeavyTold (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (w : Nat → Word) (out : Memory) : Prop :=
  ∃ x y : Text, x.at_ = r 4 - 648#64 ∧ y.at_ = r 4 - 616#64 ∧
    (w 0 = 0#64 ∧ w 3 = r 4 - 616#64 ∧ w 12 = r 4 - 648#64 ∧ w 4 = r 4 - 808#64 ∧ Forward w) ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    Settled H (lower r) (r 6) 1#64 11 [y, x] m out

section
variable (host : Host p lib fs) (cover : WitnessCover p lib H)

include host cover

set_option maxRecDepth 65536 in
/-- The reason, and the verdict in the state. -/
private theorem heavyRecorded (h : Refusing p H r u m) (room : ∃ k, H.room m (k + 11))
    {w : Nat → Word} (known : HeavyWritten p H r m w heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1096#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 1130#64) fs (HeavyTold p H r m)) := by
  have desk := h.heavyPlaces
  have deep := h.heavyDeep
  have body := h.body
  have stack : Owned (reads p) (writes p) 16 (r 4 - 808#64 - 4272#64, 4272) := desk.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨w4, w5, w3, w12, df⟩, code, later, fresh, x, x1, xs, now⟩ := known
  have two := (body.frozen later).text 82 14 (by decide) (b := 0xc17533#64) rfl (by decide)
    (by decide)
  simp only [subLiteral] at desk deep stack x1
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_secondText host code cover.heaps (w4 := by x_fact) (push := slot) (desk := desk)
    (h := now) (x1 := x1) (texts := cover.texts) (text := two) (small := by decide)
    (room := now.room room 1 (by decide))) with q out same keeps ⟨step, y, y1, ys, now⟩
  have fresh := fresh.since step (by simpa using ⟨desk.stateTwo.symm, desk.stateGap⟩)
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_invalid (code := 1#64) .block host code cover.heaps (w4 := by x_fact)
    (push := slot) (desk := turned desk) (deep := deep) (h := reorder now (us := [x, y]) (.swap ..))
    (x1 := y1) (y1 := x1) (small := by omega) (fresh := fresh)
    (room := now.room room 2 (by omega)) (few := by decide))
    with q out same keeps ⟨q0, step3, now⟩
  have now := reorder_settled now (us := [y, x]) (.swap ..)
  have code' := code .contextualCheckBlock
  exact reached ⟨x, y, by simpa only [subLiteral] using x1, by simpa only [subLiteral] using y1,
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption, by assumption, now⟩

set_option maxRecDepth 65536 in
/-- The strings go back. The result is on the stack during the calls. -/
private theorem heavyDropped (h : Refusing p H r u m) {w : Nat → Word}
    (told : HeavyTold p H r m w mid) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1130#64, w, g, mid, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 395#64) fs (Refused p H 11 r m)) := by
  have desk := h.heavyPlaces
  obtain ⟨-, stack, taken, gap, -⟩ := h
  obtain ⟨x, y, x1, y1, ⟨w0, w3, w12, w4, df⟩, code, later, now⟩ := told
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have mine : H.Owned m (r 4 - 800#64) 1 := taken_part taken (by region)
  have low : Apart (below (r 4 - 808#64)) (r 4 - 800#64, 1) := by
    unfold below
    region
  have cell : Owned (reads p) (writes p) 1 (r 4 - 800#64, 1) := by region
  have off : Apart (r 4 - 800#64, 1) (r 4 - 648#64, 32) ∧
      Apart (r 4 - 800#64, 1) (r 4 - 616#64, 32) := ⟨by region, by region⟩
  have code' := code .contextualCheckBlock
  x_run code' 1137
  refine leads_pause (known := fun out => Settled H (lower r) (r 6) 1#64 11 [y, x] m out ∧
    Linked p CoreBlockAMD64.image out ∧ Later (user p) m out ∧
    readLE out (r 4 - 800#64) 1 = 0#64) ⟨record_store now (d := r 4 - 800#64) (k := 1)
      (by region) mine ⟨(r 4 - 17544#64, 17480), by simp, by region⟩ (gap.mono (by region))
      (by simpa [x1, y1] using ⟨off.2, off.1⟩), by assumption, by assumption, by
        x_fact
        rfl⟩ ?_
  clear code' code later now
  rintro mid ⟨now, code, later, spot⟩
  simp only [subLiteral] at desk x1 y1 low mine cell
  clear stack
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709550808#64 - 4272#64, 4272) :=
    desk.stack
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_dropText (sp := r 4 + 18446744073709550808#64) host code cover.heaps
    (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
    with q out same keeps step
  have copy := drop_copy texts (by simp) step mine low
  have spot : readLE out (r 4 + 18446744073709550816#64) 1 = 0#64 := by x_fact
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  have ⟨_, _, _, _, _, _, texts⟩ := now.1
  have code' := code .contextualCheckBlock
  x_run code'
  x_heap (leads_dropText (sp := r 4 + 18446744073709550808#64) host code cover.heaps
    (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
    (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
    with q fin same keeps step
  have copy := drop_copy texts (by simp) step mine low
  have spot : readLE fin (r 4 + 18446744073709550816#64) 1 = 0#64 := by x_fact
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .contextualCheckBlock
  x_run code' 395
  exact reached ⟨by x_fact, by x_fact, by x_fact, by assumption, by assumption, now.finish.1,
    now.finish.2.1⟩

/-- The rejection of a block over the weight limit. -/
theorem Closing.heavy (site : Site p H P a rest b r m) (now : Closing p H fs c r m u heap)
    (streams : lib.Covers (streamLibrary H M)) (room : ∃ k, H.room m (k + (c + 11)))
    (next : ∀ u g heap, Halted p H fs (c + 11) 0#64 r m u heap →
      RejectedState (user p) H (r 6) 1#64 m heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 942#64, u, g, heap, fs⟩ post := by
  have stateGap := site.stateGap
  have stackTaken := now.step.owned site.stackTaken
  have more : ∃ k, H.room heap (k + 11) := now.step.left room
  have refusing : Refusing p H r u heap :=
    ⟨now.saved.code, site.stack, stackTaken, stateGap, now.fresh, site.finality.frozen now.later,
      site.height.frozen now.later, site.body.frozen now.later,
      more.imp' (· + 7) fun _ room => room, now.u4, now.u5, now.df⟩
  refine from_there (heavyPrinted host refusing streams more) fun w g one printed => ?_
  refine from_there (heavyWritten host refusing streams more printed) fun w g two written => ?_
  refine from_there (heavyRecorded host cover refusing more written) fun w g mid told => ?_
  refine from_there (heavyDropped host cover refusing told) fun w g fin done => ?_
  have ⟨w4, w0, df, code, later, step, rejected⟩ := done
  have saved := now.saved.copied host later (step.copy (taken_part stackTaken
    (show Part (r 4 - 64#64, 72) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
  refine next w g fin ⟨saved, w4, w0, df, now.later.trans later,
    now.step.trans step (by simp) ?_⟩ (rejected.before now.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 4 - 17544#64, 17544), by simp, by region⟩⟩

end

end BtcLean.Impl.ISA.X86.Chain.ContextBlock

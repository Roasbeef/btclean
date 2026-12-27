import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Desk

/-!
  # The end of four rejections of `ContextualCheckBlockHeader` on x86-64

  The rejections for the time and for the version end in two copies of the same
  code, which returns the two strings.

  Checked claims:
  * `return_called`, `return_inline`: both copies.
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
  {fs a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r w : Nat → Word} {g : Flags} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- Behind the return of both strings. -/
abbrev Ended (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (code : Word) (c : Nat)
    (m : Memory) (v : Nat → Word) (out : Memory) : Prop :=
  v 0 = 0#64 ∧ Rest r v ∧ Recorded (user p) H (places r) (r 6) code c [] m out

/-- The store of the return address by a call. -/
theorem slot {v : Word} : Changes [(r 4 + 18446744073709550808#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709550800#64) v) := by region

set_option maxRecDepth 65536 in
/-- The code behind a call of `ValidationState::Invalid`. The result of that call
is in RAX, R15 leads to the reason `y` and R14 to the message `z`. -/
theorem return_called (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (linked : HeaderCode p heap) (now : Rest r w)
    (w0 : w 0 = 0#64) (w14 : w 14 = r 4 - 440#64) (w15 : w 15 = r 4 - 600#64)
    (record : Recorded (user p) H (places r) (r 6) code c [y, z] m heap)
    (y1 : y.at_ = r 4 - 600#64) (z1 : z.at_ = r 4 - 440#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 850#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs (Ended p H r code c m)) := by
  have desk := site.low
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have stateGap := site.stateGap
  obtain ⟨w4, w5, df⟩ := now
  simp only [subLiteral] at desk w14 w15 y1 z1
  have text := linked.text
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  have own : H.Owned m (r 4 + 18446744073709550832#64) 1 := taken_part site.stackTaken (by region)
  have now := record_store (m := storeLE 1 heap (r 4 + 18446744073709550832#64) 0#64) (k := 1)
    (d := r 4 + 18446744073709550832#64) record (by region) own
    ⟨_, .tail _ (.head _), by region⟩
    (by region) (by simpa [y1, z1] using ⟨by region, by region⟩)
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  x_heap (leads_dropText host text cover.heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := y1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.two) (gap := desk.twoGap)) with q out same keeps step
  have copy := drop_copy texts (by simp) step own (by region)
  have kept : readLE out (r 4 + 18446744073709550832#64) 1 = 0#64 := by
    x_fact
    rfl
  have now := now.pop (us := []) desk step (by simpa [z1] using desk.oneGap)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  x_heap (leads_dropText host text cover.heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := z1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.one) (gap := desk.oneGap)) with q out same keeps step
  have copy := drop_copy texts (by simp) step own (by region)
  have kept : readLE out (r 4 + 18446744073709550832#64) 1 = 0#64 := by
    x_fact
    rfl
  have now := now.pop (us := []) desk step (by simp)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code' 744
  exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, now⟩

set_option maxRecDepth 65536 in
/-- The code behind the inlined copies of the strings. R12 leads to the reason `y`
and R14 to the message `z`. -/
theorem return_inline (host : Host p lib fs) (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (linked : HeaderCode p heap) (now : Rest r w)
    (w14 : w 14 = r 4 - 440#64) (w12 : w 12 = r 4 - 600#64)
    (record : Recorded (user p) H (places r) (r 6) code c [y, z] m heap)
    (y1 : y.at_ = r 4 - 600#64) (z1 : z.at_ = r 4 - 440#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 1716#64, w, g, heap, fs⟩
      (Reached (coreAMD64ContextualCheckBlockHeaderBase + 744#64) fs (Ended p H r code c m)) := by
  have desk := site.low
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  obtain ⟨w4, w5, df⟩ := now
  simp only [subLiteral] at desk w14 w12 y1 z1
  have text := linked.text
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := record.texts
  x_heap (leads_dropText host text cover.heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := y1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.two) (gap := desk.twoGap)) with q out same keeps step
  have now := record.pop (us := []) desk step (by simpa [z1] using desk.oneGap)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code'
  obtain ⟨u', v', _, _, texts⟩ := now.texts
  x_heap (leads_dropText host text cover.heaps (w4 := by x_fact) (push := slot) (h := texts)
    (mem := by simp) (x1 := z1) (stack := desk.stack) (stackTaken := desk.stackTaken)
    (own := desk.one) (gap := desk.oneGap)) with q out same keeps step
  have now := now.pop (us := []) desk step (by simp)
  have code' := linked.header .contextualCheckBlockHeader
  x_run code' 744
  exact reached ⟨by x_fact, ⟨by x_fact, by x_fact, by x_fact⟩, now⟩

end BtcLean.Impl.ISA.X86.Chain.ContextHeader

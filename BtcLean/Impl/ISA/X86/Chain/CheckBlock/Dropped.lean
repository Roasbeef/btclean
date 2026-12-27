import BtcLean.Impl.ISA.X86.Chain.CheckBlock.TxFail

/-!
  # The end of the rejection of a bad transaction in CheckBlock of Core on x86-64

  Checked claims:
  * `messageDropped`: the function returns the six strings.
  * `message`: a bad transaction rejects the block with the code `BLOCK_CONSENSUS`, and the
    function comes to the common end with the result false.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Text below taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {c d : Nat} {g : Flags}
  {tx : Tx}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709551272#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709551264#64) v) := by region

set_option hygiene false in
/-- One string is returned. The arguments are the memory, its name, the fact about its place,
and the facts about the others. -/
local macro "drop_string " mem:ident x:ident at_:ident " [" others:ident,* "]" : tactic => `(tactic|
  (have ⟨_, _, _, _, _, _, texts⟩ := now.1
   have code' := saved.code .checkBlock
   have code := saved.code
   have old := Later.refl (p := user p) (m := $mem)
   have low1 := texts.step.owned low
   have frame1 := texts.step.owned frame
   x_run code'
   x_heap (leads_dropText (sp := r 4 + 18446744073709551272#64) host code heaps
     (w4 := by x_fact) (push := slot) (h := texts) (x := $x) (mem := by simp)
     (x1 := $at_) (stack := stack') (stackTaken := desk.stackTaken)
     (own := by region) (gap := by region)) with q out same keeps step
   have gap1 : Apart (below (r 4 + 18446744073709551272#64)) (r 4 - 64#64, 72) := by region
   have gap2 : Apart (below (r 4 + 18446744073709551272#64)) (r 4 - 344#64, 40) := by region
   replace saved := saved.copied host old (drop_copy (x := $x) texts (by simp) step frame gap1)
   have copy := drop_copy (x := $x) texts (by simp) step low gap2
   replace spot : readLE out (r 4 - 328#64) 8 = r 4 - 96#64 := by x_fact
   replace spot' : readLE out (r 4 - 344#64) 8 = r 4 - 128#64 := by x_fact
   clear copy gap1 gap2 low1 frame1 old
   replace now := now.pop (us := []) desk step (by
     simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
       forall_eq, false_imp_iff, implies_true, $[$others:ident],*]
     try exact ⟨by region, by region, by region, by region, by region⟩
     try exact ⟨by region, by region, by region, by region⟩
     try exact ⟨by region, by region, by region⟩
     try exact ⟨by region, by region⟩
     try region)
   clear texts step))

set_option maxRecDepth 65536 in
/-- The six strings are returned. -/
theorem messageDropped (site : Site p H params b r m) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) {x y z t v e : Text}
    (four : Quartet r x y z t) (v1 : v.at_ = r 4 - 264#64) (e1 : e.at_ = r 4 - 168#64)
    (now : Dropping p H fs c [v, e, t, z, y, x] r m u heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1323#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 64#64) fs fun u heap =>
        InsertSaved p fs r m heap ∧ Refused p H c (ranges r) r m u heap) := by
  have desk := (message_places site).1
  have stack := site.stack
  have stackTaken := site.stackTaken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨saved, u4, u0, u12, u3, u13, u15, df, spot, spot', later, now⟩ := now
  obtain ⟨x1, y1, z1, t1, _, _, _, _⟩ := four
  have low := taken_part stackTaken (show Part (r 4 - 344#64, 40) _ by region)
  have frame := taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region)
  simp only [subLiteral] at desk x1 y1 z1 t1 v1 e1
  have stack' : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551272#64 - 4272#64, 4272) :=
    desk.stack
  drop_string heap v v1 [e1, t1, z1, y1, x1]
  drop_string out e e1 [t1, z1, y1, x1]
  drop_string out t t1 [z1, y1, x1]
  drop_string out z z1 [y1, x1]
  drop_string out y y1 [x1]
  drop_string out x x1 [x1]
  have code' := saved.code .checkBlock
  x_run code' 64
  exact reached ⟨saved, by x_fact, by x_fact, by x_fact, saved.code, by assumption, now.finish.1,
    now.finish.2.1⟩

/-- A bad transaction. The function prints its reason and rejects the block. -/
theorem message (site : Site p H params b r m) (host : Host p lib fs)
    (heaps : lib.Covers (heapLibrary (native H))) (makers : lib.Covers (makerLibrary H))
    (now : Failed p H fs d r m tx u heap) (room : ∃ k, H.room m (k + (d + 12))) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1176#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 64#64) fs fun u heap =>
        InsertSaved p fs r m heap ∧ Refused p H (d + 12) (ranges r) r m u heap) := by
  refine from_there (messageHalf site host heaps makers now room) ?_
  rintro w g fin ⟨x, y, z, t, four, now⟩
  refine from_there (messageDone site host heaps makers four now room) ?_
  rintro w g fin ⟨v, e, v1, e1, now⟩
  exact messageDropped site host heaps four v1 e1 now

end BtcLean.Impl.ISA.X86.Chain.CheckBlock

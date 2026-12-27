import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Desk

/-!
  # The end of four rejections of `ContextualCheckBlockHeader` on RV64

  The rejections for the time and for the version end in two copies of the same
  code, which returns the two strings.

  Checked claims:
  * `return_first`, `return_second`: both copies.
  * `return_third`: the code in front of the first copy sets the mode.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a code : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u w : Nat → Word} {shows : Nat → Prop} {y z : Text} {c : Nat}

/-- Behind the calls of a rejection. Registers 9 and 22 lead to the strings. -/
abbrev Behind (p : Permissions) (lib : Library) (cell : Word) (r w : Nat → Word)
    (heap : Memory) : Prop :=
  Rest cell r w ∧ w 9 = r 2 - 632#64 ∧ w 22 = r 2 - 480#64 ∧ Host p lib cell heap ∧
    HeaderCode p heap

/-- Behind the return of both strings. -/
abbrev Ended (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (code : Word) (c : Nat) (m : Memory) (v : Nat → Word) (out : Memory) : Prop :=
  v 8 = 0#64 ∧ Rest cell r v ∧ Host p lib cell out ∧ HeaderCode p out ∧
    Recorded p H (places r) (r 11) code c [] m out ∧ ShortState (r 11) out

/-- Run one of the two copies of the code that returns the strings. -/
local macro "return_strings " cover:ident site:ident behind:ident now:ident z1:ident y1:ident
    short:ident :
    tactic => `(tactic|
  (have desk := Site.low $site
   have stack := desk.stack
   obtain ⟨⟨w2, w23, kept⟩, w9, w22, host, ready⟩ := $behind
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
   have code' := ready.header .contextualCheckBlockHeader
   have now := $now
   rv_run code'
   obtain ⟨u', v', _, _, texts⟩ := now.texts
   rv_heap (texts.dispose (cell := cell) (by simp) $y1 host ready.text (Cover.heaps $cover)
     desk.stack desk.stackTaken desk.two desk.twoGap) with q out same keeps step
   have short := now.short (us := []) desk step $short
   have now := now.pop (us := []) desk step (by simpa [$z1:ident] using desk.oneGap)
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code'
   obtain ⟨u', v', _, _, texts⟩ := now.texts
   rv_heap (texts.dispose (cell := cell) (by simp) $z1 host ready.text (Cover.heaps $cover)
     desk.stack desk.stackTaken desk.one desk.oneGap) with q out same keeps step
   have short := now.short (us := []) desk step short
   have now := now.pop (us := []) desk step (by simp)
   have code' := ready.header .contextualCheckBlockHeader
   rv_run code' 536
   exact reached ⟨by rv_fact, ⟨by rv_fact, by rv_fact, by rv_keeps⟩, host, ready, now, short⟩))

set_option maxRecDepth 65536 in
/-- The first copy. -/
theorem return_first (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (behind : Behind p lib cell r w heap)
    (now : Recorded p H (places r) (r 11) code c [y, z] m heap) (z1 : z.at_ = r 2 - 632#64)
    (y1 : y.at_ = r 2 - 480#64) (short : ShortState (r 11) heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 690#64, w, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Ended p lib H cell r code c m)) := by
  return_strings cover site behind now z1 y1 short

set_option maxRecDepth 65536 in
/-- The second copy. Register 10 is the result of the function. -/
theorem return_second (cover : Cover p lib H shows) (site : Site p H P a x last rest r m)
    (behind : Behind p lib cell r w heap) (w10 : w 10 = 0#64)
    (now : Recorded p H (places r) (r 11) code c [y, z] m heap) (z1 : z.at_ = r 2 - 632#64)
    (y1 : y.at_ = r 2 - 480#64) (short : ShortState (r 11) heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 1280#64, w, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Ended p lib H cell r code c m)) := by
  return_strings cover site behind now z1 y1 short

set_option maxRecDepth 65536 in
/-- The mode of the state is set in front of the first copy. -/
theorem return_third {s t : Text} (cover : Cover p lib H shows)
    (site : Site p H P a x last rest r m) (behind : Behind p lib cell r w heap)
    (w18 : w 18 = r 11)
    (now : Recording p H (places r) (r 11) code c [t, s, y, z] m heap)
    (z1 : z.at_ = r 2 - 632#64) (y1 : y.at_ = r 2 - 480#64) (s1 : s.at_ = r 11 + 8#64)
    (t1 : t.at_ = r 11 + 40#64) (small : s.size + 1 ≤ 57344 ∧ t.size + 1 ≤ 57344) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 674#64, w, heap⟩
      (Reached (coreRV64ContextualCheckBlockHeaderBase + 536#64)
        (Ended p lib H cell r code c m)) := by
  have desk := site.low
  have object := site.state.object
  obtain ⟨⟨w2, w23, kept⟩, w9, w22, host, ready⟩ := behind
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have mode := now.mode
  have code' := ready.header .contextualCheckBlockHeader
  rv_run code' 690
  rv_run code' 690
  have short := now.short s1 t1 small (stores (r 11) (v := 1#64))
  have now := desk.recorded now z1 y1 s1 t1 (stores (r 11)) (stored _ (v := 1#64) (by decide))
  exact return_first cover site ⟨⟨by rv_fact, by rv_fact, by rv_keeps⟩, by rv_fact, by rv_fact,
    host, ready⟩ now z1 y1 short

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader

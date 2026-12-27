import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Calls

/-!
  # The end of a rejection in `AcceptBlockHeader` of Core on RV64

  At the end of each rejection the function returns the blocks of two strings on the stack.
  The code has this part twice.

  Checked claims:
  * `refuse_first`, `refuse_second`: the state keeps the rejection, and the function is about to
    return false.
  * `leave`: the epilogue returns register 8.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a b c log code : Word}
  {R : List (Word × Nat)} {d cost : Nat} {us vs : List Text} {s t y z : Text} {r w u : Nat → Word}
  {m heap : Memory} {shows : Nat → Prop}

/-- The registers in front of the epilogue. The result is `v`. -/
def Leaving (cell : Word) (r u : Nat → Word) (v : Word) : Prop :=
  u 2 = r 2 - 544#64 ∧ u 24 = cell ∧ Keeps [3, 4] u r ∧ u 8 = v

/-- The state is rejected with the code `code`, and the function is about to return false.
Since the memory `m` at the start only the ranges `R` and new blocks have changed. -/
def Refused (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (code : Word) (m : Memory)
    (v : Nat → Word) (heap : Memory) : Prop :=
  Leaving cell r v 0#64 ∧ Frame p lib cell r heap ∧ Frozen p m heap ∧ Since H [] R d m heap ∧
    RejectedState p H (r 12) code m heap

/-- The registers in front of the return of the strings. -/
def Dropping (cell : Word) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 544#64 ∧ u 24 = cell ∧ Keeps [3, 4] u r ∧ u 19 = r 2 - 152#64 ∧
    u 20 = r 2 - 184#64

/-- Run one of the two copies. -/
local macro "refuse " now:ident site:ident cover:ident all:ident parts:ident y1:ident z1:ident
    s1:ident t1:ident regs:ident : tactic => `(tactic|
  (obtain ⟨w2, w24, kept, w19, w20⟩ := $regs
   have stack := Site.stack $site
   have state := FreshState.object (Site.state $site)
   have now := $now
   have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.drop (b := r 2 - 152#64) $site $cover $all $y1) with q out same keeps ⟨next, stay⟩
   have now := next same
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code'
   rv_heap (now.drop (b := r 2 - 184#64) $site $cover $all $z1) with q2 out2 same2 keeps2
     ⟨next2, stay2⟩
   have now := next2 same2
   have code' := now.frame.code.index .acceptBlockHeader
   rv_run code' 152
   refine reached ⟨⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩, now.frame, now.same,
     now.texts.step, ?_⟩
   have texts := now.texts
   rw [$parts:ident] at texts
   exact texts.rejected $s1 $t1 (by rv_fact) (by rv_fact)))

set_option maxRecDepth 65536 in
/-- The copy that sets the result itself. -/
theorem refuse_first (now : Inside p lib H cell x R d (us ++ y :: z :: vs) r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (parts : us ++ vs = [t, s]) (y1 : y.at_ = r 2 - 152#64)
    (z1 : z.at_ = r 2 - 184#64) (s1 : s.at_ = r 12 + 8#64) (t1 : t.at_ = r 12 + 40#64)
    (mode : readLE heap (r 12) 4 = 1#64) (result : readLE heap (r 12 + 4#64) 4 = code)
    (regs : Dropping cell r w) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 318#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) (Refused p lib H cell R d r code m)) := by
  refuse now site cover all parts y1 z1 s1 t1 regs

set_option maxRecDepth 65536 in
/-- The copy that returns the result of `Invalid`. -/
theorem refuse_second (now : Inside p lib H cell x R d (us ++ y :: z :: vs) r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (parts : us ++ vs = [t, s]) (y1 : y.at_ = r 2 - 152#64)
    (z1 : z.at_ = r 2 - 184#64) (s1 : s.at_ = r 12 + 8#64) (t1 : t.at_ = r 12 + 40#64)
    (mode : readLE heap (r 12) 4 = 1#64) (result : readLE heap (r 12 + 4#64) 4 = code)
    (regs : Dropping cell r w) (w10 : w 10 = 0#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 648#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) (Refused p lib H cell R d r code m)) := by
  refuse now site cover all parts y1 z1 s1 t1 regs

set_option maxRecDepth 65536 in
/-- The epilogue returns register 8. -/
theorem leave {v : Word} {post : State → Prop} (frame : Frame p lib cell r heap)
    (stack : Owned p.readable p.writable 16 (stackOf r)) (regs : Leaving cell r u v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 152#64, u, heap⟩ post := by
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := frame
  obtain ⟨u2, u24, kept, u8⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.index .acceptBlockHeader
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

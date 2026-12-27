import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Judged
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Regs

/-!
  # The end of a failed check in `AcceptBlockHeader` of Core on x86-64

  The function prints the state and the block hash into two strings and writes them into the
  log. The code has this part twice, once for `CheckBlockHeader` and once for
  `ContextualCheckBlockHeader`. Both parts share the end.

  Checked claims:
  * `judged_first`, `judged_second`: with or without a message, the function returns false and
    the state is rejected.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log code : Word}
  {R : List (Word × Nat)} {d e : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags} {s v : Text}

set_option maxRecDepth 65536 in
/-- The function returns false without a message. -/
private theorem judged_quiet (h : Judged p H fs x R d [] r code s v m heap) (few : d ≤ e)
    (rest : Rest r u) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 387#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R e r code m)) := by
  obtain ⟨u4, u5, df⟩ := rest
  have code' := h.now.frame.code.index .acceptBlockHeader
  x_run code' 198
  exact reached (h.refused few (by x_fact) ⟨by x_fact, by x_fact, by x_fact⟩)

set_option maxRecDepth 65536 in
/-- The end of the message. The strings `y` with the hash and `z` with the state go back. -/
private theorem message_end {y z : Text} (h : Judged p H fs x R d [y, z] r code s v m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d ≤ e) (y1 : y.at_ = r 4 - 136#64) (z1 : z.at_ = r 4 - 104#64)
    (u4 : u 4 = r 4 - 248#64) (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = r 4 - 104#64)
    (u13 : u 13 = r 4 - 136#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1070#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs (Refused p H fs R e r code m)) := by
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have now := h.now
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := y1) (w4 := by x_fact)
    (w7 := by x_fact)) with q1 out1 same1 keeps1 ⟨next1, stay1, _⟩
  have now := next1 same1
  have h := h.next (vs := [z]) now stay1
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.drop (us := []) site cover all (at_ := z1) (w4 := by x_fact)
    (w7 := by x_fact)) with q2 out2 same2 keeps2 ⟨next2, stay2, _⟩
  have now := next2 same2
  have h := h.next (vs := []) now stay2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 198
  exact reached (h.refused few (by x_fact) ⟨by x_fact, by x_fact, by x_fact⟩)

/-- The state can be printed after the store of a return address. -/
private theorem pushed_arguments {old : Memory} {w : Nat → Word} {us : List Text}
    (h : Judged p H fs x R d us r code s v m heap)
    (site : Site p lib H P genesis I x fs a c r m) (all : stackOf r ∈ R)
    (push : Changes [deep r] heap old) (w6 : w 6 = r 2) : Arguments p H log c w old .state :=
  have ⟨now, stay, _⟩ := h.now.pushed site all push
  (h.next now stay).arguments site w6

/-- Print the state and the hash and write the message. -/
local macro "print_state " h:ident site:ident cover:ident all:ident linked:ident
    y1:ident z1:ident format:term:max : tactic => `(tactic|
  (x_run $linked
   have now := Judged.now $h
   x_heap (now.print $site $cover $all (few := by omega) (b := r 4 - 104#64) (slot := .inl rfl)
     (free := by simpa using Judged.off $h $site (b := r 4 - 104#64) (by region))
     (w7 := by x_fact) (f := .state) (builds := rfl)
     (arguments := pushed_arguments $h $site $all (by region) (by x_fact))) with q3 out3 same3
     keeps3 ⟨stay3, locals3, z, $z1, small, next3⟩
   have now := next3 same3
   have $h := ($h).next (vs := [z]) now stay3
   have $linked := now.frame.code.index .acceptBlockHeader
   x_run $linked
   x_heap (now.hashText $site $cover $all (few := by omega) (b := r 4 - 136#64)
     (slot := .inr rfl) (free := by
       simpa [$z1:ident] using ⟨by bv_omega, Judged.off $h $site (b := r 4 - 136#64) (by region)⟩)
     (w7 := by x_fact)) with q4 out4 same4 keeps4 ⟨stay4, locals4, y, $y1, small', next4⟩
   have now := next4 same4
   have $h := ($h).next (vs := [y, z]) now stay4
   have $linked := now.frame.code.index .acceptBlockHeader
   x_run $linked
   x_heap (now.tellThree $site $cover $all (few := by omega) (mem := .head _)
     (mem' := .tail _ (.head _)) (small := small') (small' := small) (at_ := $y1) (at' := $z1)
     (w4 := by x_fact) (names := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩)
     (format := $format)) with q5 out5 same5 keeps5 ⟨next5, stay5, locals5⟩
   have now := next5 same5
   have $h := ($h).next (vs := [y, z]) now stay5
   have $linked := now.frame.code.index .acceptBlockHeader))

set_option maxRecDepth 65536 in
/-- `CheckBlockHeader` has failed. -/
theorem judged_first (h : Judged p H fs x R d [] r code s v m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 20 ≤ acceptCost I) (regs : Regs c r u heap) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 959#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r code m)) := by
  obtain ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have now := h.now
  simp only [subLiteral] at s2
  have code' := now.frame.code.index .acceptBlockHeader
  ask_log now site cover all s2 code' out2 stay
  have h := h.next (vs := []) now stay
  x_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact judged_quiet h (by omega) ⟨by x_fact, by x_fact, by x_fact⟩
  print_state h site cover all code' y1 z1 (.inl (by x_fact))
  exact message_end h site cover all (by omega) (by simpa only [subLiteral] using y1)
    (by simpa only [subLiteral] using z1) (by x_fact) (by x_fact) (by x_fact)
    (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- `ContextualCheckBlockHeader` has failed. -/
theorem judged_second (h : Judged p H fs x R d [] r code s v m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 20 ≤ acceptCost I) (u4 : u 4 = r 4 - 232#64)
    (u5 : u 5 = r 4 - 8#64) (u14 : u 14 = r 4 - 168#64) (df : Forward u)
    (s2 : readLE heap (r 4 - 192#64) 8 = r 2) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 2030#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
        (Refused p H fs R (d + 20) r code m)) := by
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have now := h.now
  simp only [subLiteral] at s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  x_heap (now.tell site cover all (few := by omega) (f := .accept) (quiet := rfl)
    (arguments := ⟨by x_fact, by x_fact⟩)) with q2 out2 same2 keeps2 ⟨next2, stay, locals⟩
  have now := next2 same2
  have h := h.next (vs := []) now stay
  have s2 := state_kept locals s2
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact judged_quiet h (by omega) ⟨by x_fact, by x_fact, by x_fact⟩
  print_state h site cover all code' y1 z1 (.inr (by x_fact))
  x_run code' 1070
  exact message_end h site cover all (by omega) (by simpa only [subLiteral] using y1)
    (by simpa only [subLiteral] using z1) (by x_fact) (by x_fact) (by x_fact)
    (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader

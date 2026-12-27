import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Calls

/-!
  # Questions to the log inside `AcceptBlockHeader` of Core on RV64

  Before each message the function calls `LogInstance` and `WillLogCategoryLevel`. The
  compiler made a copy of these two calls for each message.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

/-- Run the two calls. The fact `now` about the memory, the fact `fresh` about the state and the
code `linked` are the ones after the calls. -/
macro "ask_log " now:ident site:ident cover:ident all:ident fresh:ident linked:ident
    out:ident : tactic => `(tactic|
  (rv_run $linked
   rv_heap (Inside.ask $now $site $cover $all (by first | omega | (unfold acceptCost; omega)))
     with q1 out1 same1 keeps1 ⟨next1, stay1, answer⟩
   have $now := next1 same1
   have $fresh := Inside.fresh $now $site $fresh stay1
   have $linked := $(now).frame.code.index .acceptBlockHeader
   rv_run $linked
   rv_heap (Inside.tell $now .level rfl $site $cover $all
     (by first | omega | (unfold acceptCost; omega)) ⟨by rv_fact, by rv_fact, by rv_fact⟩)
     with q2 $out same2 keeps2 ⟨next2, stay2⟩
   have $now := next2 same2
   have $fresh := Inside.fresh $now $site $fresh stay2
   have $linked := $(now).frame.code.index .acceptBlockHeader))

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

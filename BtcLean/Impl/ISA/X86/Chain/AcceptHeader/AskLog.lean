import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Calls

/-!
  # The question to the log in `AcceptBlockHeader` of Core on x86-64

  The function asks `LogInstance` for the log and then the log for the level of the messages
  about validation.

  Checked claims:
  * `state_kept`: a call that keeps the local variables keeps the one with the address of the
    state.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The local variable with the address of the state survives a call. -/
theorem state_kept {r : Nat → Word} {heap out : Memory}
    (copy : Copy heap out (r 4 + 18446744073709551384#64) (r 4 + 18446744073709551384#64) 64)
    (s2 : readLE heap (r 4 + 18446744073709551424#64) 8 = r 2) :
    readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact

/-- Run the two calls. The fact `now` about the memory, the fact `fresh` about the state, the
fact `s2` about the local variable and the code `linked` are the ones after the calls. -/
macro "ask_log " now:ident site:ident cover:ident all:ident fresh:ident s2:ident linked:ident
    out:ident : tactic => `(tactic|
  (x_run $linked
   x_heap (Inside.ask $now $site $cover $all (few := by
     first | omega | (unfold acceptCost; omega))) with q1 out1 same1 keeps1
     ⟨next1, answer, stay1, locals1⟩
   have $now := next1 same1
   have $fresh := Inside.fresh $now $site $fresh stay1
   have $s2 := state_kept locals1 $s2
   have $linked := $(now).frame.code.index .acceptBlockHeader
   x_run $linked
   x_heap (Inside.tell $now $site $cover $all (few := by
     first | omega | (unfold acceptCost; omega)) (f := .level) (quiet := rfl)
     (arguments := ⟨by x_fact, by x_fact, by x_fact⟩)) with q2 $out same2 keeps2
     ⟨next2, stay2, locals2⟩
   have $now := next2 same2
   have $fresh := Inside.fresh $now $site $fresh stay2
   have $s2 := state_kept locals2 $s2
   have $linked := $(now).frame.code.index .acceptBlockHeader))

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader

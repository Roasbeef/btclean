import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Known

/-!
  # The end of `AcceptBlockHeader` for an accepted header in Core on RV64

  `AddToBlockIndex` has returned the entry. The function stores it for the caller and writes a
  message into the log. The level of the message depends on `IsInitialBlockDownload`.

  Checked claims:
  * `accept_tail`: the function is about to return true, and the caller has the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p q : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log z : Word}
  {R : List (Word × Nat)} {d cost : Nat} {t : Text} {r w : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop}

/-- A call that changes the stack and returns new blocks keeps the place for the entry. -/
private theorem place_copy {gone S : List (Word × Nat)} {ts : List Text} {out : Memory}
    (now : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m)
    (keeps : H.Keeps (gone ++ S) heap out) (new : ∀ s ∈ gone, Unused H m s)
    (gap : ∀ s ∈ S, Part s (stackOf r)) (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    r 13 ≠ 0#64 → readLE out (r 13) 8 = z := by
  intro some
  obtain ⟨_, taken, away, _⟩ := site.place some
  have copy : Copy heap out (r 13) (r 13) 8 := fun _ lt =>
    keeps.byte (now.texts.step.owned taken) (fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact ((new s mem).apart taken).reads
      · exact (away.mono (gap s mem)).reads) lt
  have := given some
  rv_fact

/-- So does a store of arguments. -/
private theorem place_stay {ts : List Text} {out : Memory}
    (now : Inside p lib H cell x R d ts r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (stores : Changes [spare r] heap out)
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    r 13 ≠ 0#64 → readLE out (r 13) 8 = z := by
  have stack := site.stack
  exact place_copy (gone := []) now site (.changes stores (List.forall_mem_singleton.mpr
    (taken_part (now.texts.step.owned site.stackTaken)
      (show Part (spare r) (stackOf r) by region)))) (by simp)
    (List.forall_mem_singleton.mpr (by region)) given

/-- The registers while the function writes the last message. -/
private structure Late (cell c : Word) (r w : Nat → Word) : Prop where
  w2 : w 2 = r 2 - 544#64
  w8 : w 8 = c
  w20 : w 20 = r 2 - 184#64
  w24 : w 24 = cell
  kept : Keeps [3, 4] w r

set_option maxRecDepth 65536 in
/-- The function returns the block of the message. -/
private theorem tail_drop (now : Inside p lib H cell x R d [t] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (t1 : t.at_ = r 2 - 184#64) (regs : Late cell c r w)
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 938#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) (Accepted p lib H cell R d r z m)) := by
  obtain ⟨w2, w8, w20, w24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.drop (us := []) site cover all t1) with q1 out1 same1 keeps1 ⟨next1, stay1⟩
  have given := place_copy now site keeps1 (now.texts.new t (.head _)) (by simpa using by region)
    given
  have now := next1 same1
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 152
  exact reached ⟨⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩, now.frame, now.same,
    now.texts.step, given⟩

set_option maxRecDepth 65536 in
/-- The function writes the message. -/
private theorem tail_print (now : Inside p lib H cell x R d [t] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 4 ≤ cost) (small : t.size + 1 ≤ 2 ^ 20)
    (t1 : t.at_ = r 2 - 184#64) (regs : Late cell c r w) (w17 : w 17 = 0x9b48b0#64)
    (one : readLE heap (r 2 - 544#64) 8 = r 2 - 184#64)
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 914#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Accepted p lib H cell R (d + 4) r z m)) := by
  obtain ⟨w2, w8, w20, w24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.tell .one rfl site cover all (by omega) ⟨⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact⟩, by rv_fact, by simp only [↓readPut]; region, by
      simp only [↓readPut, one]
      exact now.printable site (.head _) small t1⟩)
    with q1 out1 same1 keeps1 ⟨next1, stay1⟩
  have given := place_copy (gone := []) now site keeps1 (by simp) (by simpa using by region) given
  exact tail_drop (next1 same1) site cover all t1 ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_keeps⟩ given

set_option maxRecDepth 65536 in
/-- The function chooses the level of the message. -/
private theorem tail_level (now : Inside p lib H cell x R d [t] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 16 ≤ cost) (small : t.size + 1 ≤ 2 ^ 20)
    (t1 : t.at_ = r 2 - 184#64) (regs : Late cell c r w)
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 430#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Accepted p lib H cell R (d + 16) r z m)) := by
  obtain ⟨w2, w8, w20, w24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.tell .download rfl site cover all (by omega) (show _ = c by rv_fact))
    with q1 out1 same1 keeps1 ⟨next1, stay1⟩
  have given := place_copy (gone := []) now site keeps1 (by simp) (by simpa using by region) given
  have now := next1 same1
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code' 914
    refine leads_pause (known := fun out => Changes [spare r] out1 out ∧
      readLE out (r 2 - 544#64) 8 = r 2 - 184#64) ⟨by region, by rv_fact⟩ ?_
    rintro out2 ⟨stores, one⟩
    have given := place_stay now site stores given
    obtain ⟨_, now, stay⟩ := now.args site all stores
    exact tail_print (now.less (e := d + 12) (by omega)) site cover all (by omega) small t1
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) one given
  rv_run code'
  rv_heap (now.ask site cover all (by omega)) with q2 out2 same2 keeps2 ⟨next2, stay2, answer⟩
  have given := place_copy (gone := []) now site keeps2 (by simp) (by simpa using by region) given
  have now := next2 same2
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.tell .level rfl site cover all (by omega) ⟨by rv_fact, by rv_fact, by rv_fact⟩)
    with q3 out3 same3 keeps3 ⟨next3, stay3⟩
  have given := place_copy (gone := []) now site keeps3 (by simp) (by simpa using by region) given
  have now := next3 same3
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_branch (fun yes => ?_) fun no => ?_
  · exact (tail_drop (now.less (e := d + 16) (by omega)) site cover all t1 ⟨by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ given)
  · rv_run code' 914
    refine leads_pause (known := fun out => Changes [spare r] out3 out ∧
      readLE out (r 2 - 544#64) 8 = r 2 - 184#64) ⟨by region, by rv_fact⟩ ?_
    rintro out4 ⟨stores, one⟩
    have given := place_stay now site stores given
    obtain ⟨_, now, stay⟩ := now.args site all stores
    exact tail_print (now.less (e := d + 12) (by omega)) site cover all (by omega) small t1
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact) one given

set_option maxRecDepth 65536 in
/-- The function builds the text of the message from the block hash and the height. -/
private theorem tail_text (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (few : d + 24 ≤ cost) (w2 : w 2 = r 2 - 544#64) (w8 : w 8 = c)
    (w9 : w 9 = z) (w18 : w 18 = r 2 - 216#64) (w24 : w 24 = cell) (kept : Keeps [3, 4] w r)
    (height : Shown p.readable 4 (z + 24#64, 4))
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = z) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 376#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Accepted p lib H cell R (d + 24) r z m)) := by
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.hashText site cover all (by omega) (.inr rfl) (by simp)
    (a := r 2 - 216#64) (by region) (w11 := by rv_fact))
    with q1 out1 same1 keeps1 ⟨stay1, _, s, s1, small1, next1⟩
  have given := place_copy (gone := []) now site keeps1 (by simp)
    (by simpa using ⟨by region, by region⟩) given
  have now := next1 same1
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  have print : ∀ b, b = r 2 - 152#64 → Printable p H b out1 := by
    rintro _ rfl
    exact now.printable site (.head _) small1 s1
  have shown : ∀ b, b = z + 24#64 → Shown p.readable 4 (b, 4) := by
    rintro _ rfl
    exact height
  rv_heap (now.print .header rfl site cover all (by omega) (b := r 2 - 184#64) (.inl rfl)
    (by simp [s1]) ⟨⟨by rv_fact, now.frame.code.texts⟩,
      print _ (by rv_fact), shown _ (by rv_fact)⟩)
    with q2 out2 same2 keeps2 ⟨stay2, _, t, t1, small2, next2⟩
  have given := place_copy (gone := []) now site keeps2 (by simp)
    (by simpa using ⟨by region, by region⟩) given
  have now := next2 same2
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.drop (us := [t]) site cover all s1) with q3 out3 same3 keeps3 ⟨next3, stay3⟩
  have given := place_copy now site keeps3 (now.texts.new s (by simp))
    (by simpa using by region) given
  exact tail_level (now := (next3 same3).less (e := d + 8) (by omega)) site cover all (by omega)
    small2 t1 ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ given

set_option maxRecDepth 65536 in
/-- The function has the entry `z`. It gives the entry to the caller, writes the message and
returns true. -/
theorem accept_tail (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p q lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (place : r 13 ≠ 0#64 → (r 13, 8) ∈ R) (few : d + 24 ≤ cost)
    (regs : Regs cell c r w) (w10 : w 10 = z) (height : Shown p.readable 4 (z + 24#64, 4)) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 366#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Accepted p lib H cell R (d + 24) r z m)) := by
  obtain ⟨w2, w8, w9, w18, w21, w22, w23, w24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  have stored : Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 366#64, w, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 376#64) fun v out => v 2 = r 2 - 544#64 ∧
        v 8 = c ∧ v 9 = z ∧ v 18 = r 2 - 216#64 ∧ v 24 = cell ∧ Keeps [3, 4] v r ∧
          Inside p lib H cell x R d [] r m out ∧ (r 13 ≠ 0#64 → readLE out (r 13) 8 = z)) := by
    rv_run code'
    refine leads_branch (fun none => ?_) fun some => ?_
    · exact reached ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps, now,
        fun some => absurd none some⟩
    · obtain ⟨own, _, _, _⟩ := site.place some
      rv_run code' 376
      refine leads_pause (known := fun out => Changes [(r 13, 8)] heap out ∧
        readLE out (r 13) 8 = z) ⟨by region, by rv_fact⟩ ?_
      rintro out ⟨stores, given⟩
      obtain ⟨_, now, stay⟩ := now.placed site some (place some) stores
      exact reached ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps, now,
        fun _ => given⟩
  refine from_there stored ?_
  rintro v out ⟨w2, w8, w9, w18, w24, kept, now, given⟩
  exact tail_text now site cover all few w2 w8 w9 w18 w24 kept height given

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

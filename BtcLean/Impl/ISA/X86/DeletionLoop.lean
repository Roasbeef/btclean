import BtcLean.Impl.ISA.X86.DeletionCopies
import BtcLean.Impl.ISA.X86.GoShortened
import BtcLean.Impl.ISA.X86.OpEndRun

/-!
  # The loop of FindAndDelete on x86-64

  At every opcode boundary the loop removes all occurrences of the pattern.
  Then it asks for the next boundary. At the end of the script, or at an opcode
  that cannot be read, it returns.

  Checked claims:
  * Each pass moves to a later offset or returns.
  * The loop returns the result of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (findAndDelete)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link src pat buf : Word}
  {depth cap pos next cost : Nat} {I : Word → Prop} {start first : Memory}
  {code pattern out : List UInt8} {changed : Bool} {s : State} {post : State → Prop}

/-- The state after the return, in terms of the frame. -/
def Done (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src : Word) (code pattern : List UInt8) (cap : Nat)
    (t : State) : Prop :=
  Runs link (sp + word 128) g t ∧
    Shortened p H src code (findAndDelete code pattern) cap t.regs first t.mem ∧
    Kept p H layout sp g depth I start first [] (H.charge code.length) t.mem

/-- The state after the loop asked for the next opcode. -/
def Asked (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src pat buf : Word) (code pattern : List UInt8)
    (cap pos : Nat) (out : List UInt8) (changed : Bool) (s : State) : Prop :=
  Runs (here + 527) sp g s ∧ s.regs 0 = Spend.cursorWord (Spend.nextCursor code pos) ∧
    ¬pattern <+: code.drop pos ∧
    Held p H sp g depth I start first buf code.length out
      (testing buf code.length out.length pos changed ++
        args link src code.length cap pat pattern.length) s.mem ∧
    Spend.Deletion code pattern pos pos out changed

/-- Without a further opcode the routine returns the result of the rule. -/
private theorem Asked.finish (now : Asked p H sp g depth I start first link src pat buf code
      pattern cap pos out changed s) (needs : Needs p lib H depth I start)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src pat code pattern cap)
    (back : link.toNat < 2 ^ 47) (stop : Spend.nextCursor code pos = none) :
    Served p lib (Done p H sp g depth I start first link src code pattern cap) s := by
  obtain ⟨run, value, miss, held, plan⟩ := now
  have deep := needs.deep
  have bound := given.bound
  have order := plan.order
  have room := plan.room
  rw [stop] at value
  cases changed with
  | false =>
    refine .block (unchanged held.kept needs.code needs.user back run value)
      fun t ⟨run, ptr, size, room, mem⟩ => .done ⟨run, ?_, ?_⟩
    · rw [plan.kept miss stop, mem]
      exact ⟨size, fun i hi => by
        rw [ptr]
        exact (held.kept.same given.source i hi).trans (given.stored i hi), .inl ⟨rfl, ptr, room⟩⟩
    rw [mem]
    exact held.kept.forget fun _ mem => by cases mem
  | true =>
    have shorter := plan.shorter miss stop
    have whole := plan.last miss stop
    have size := Spend.scriptChunk_length (cut := pos) (le_refl code.length)
    have chunk : Spend.scriptChunk code pos code.length = code.drop pos := by
      rw [Spend.scriptChunk, List.take_length]
    refine .block (rest held.kept.rebase needs.code needs.user (by omega) run value
      ⟨order.2, given.fits, given.limit⟩ (by omega)) fun t ⟨q, k, at_, dst, from', count⟩ => ?_
    have held := held.join k
    obtain ⟨source, bytes⟩ := piece (held.kept.source given.source)
      (fun i hi => (held.kept.same given.source i hi).trans (given.stored i hi))
      ⟨order.2, le_rfl⟩ given.fits
    refine held.kept.append needs.copies at_ needs.move (by omega) (canonical (k := 703)
      (by decide)) held.own held.free held.stored dst from' (by rw [count, size]) (by omega)
      (by omega) source bytes fun u run kept own stored => ?_
    rw [chunk, whole] at stored
    refine .block (Deletion.changed kept needs.code needs.user back run)
      fun v ⟨run, ptr, size, room, mem⟩ => .done ⟨run, ?_, ?_⟩
    · have total : out.length + (code.length - pos) = (findAndDelete code pattern).length := by
        rw [← whole, List.length_append, List.length_drop]
      rw [mem]
      refine ⟨by rw [size, total], by rw [ptr]; exact stored, .inr ⟨code.length, shorter.le,
        le_rfl, by omega, room, ?_⟩⟩
      rw [ptr]
      exact New.of_owned own held.free
    rw [mem]
    exact kept.forget fun _ mem => by cases mem

/-- After a failed test the loop asks for the next opcode. -/
private theorem ask (run : Runs (here + 498) sp g s)
    (regs : Compared code.length pattern.length pos changed s.regs)
    (no : (s.regs 0).truncate 8 = 0) (miss : ¬pattern <+: code.drop pos)
    (held : Held p H sp g depth I start first buf code.length out
      (testing buf code.length out.length pos changed ++
        args link src code.length cap pat pattern.length) s.mem)
    (plan : Spend.Deletion code pattern pos pos out changed) (needs : Needs p lib H depth I start)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src pat code pattern cap)
    (next : ∀ t, Asked p H sp g depth I start first link src pat buf code pattern cap pos out
      changed t → Served p lib post t) : Served p lib post s := by
  have deep := needs.deep
  refine .block (Deletion.miss held.kept needs.code needs.user (by omega) run regs no)
    fun t ⟨at_, base, total, cursor⟩ => ?_
  have source := held.kept.source given.source
  have stored : Stored src code s.mem := fun i hi =>
    (held.kept.same given.source i hi).trans (given.stored i hi)
  refine .block (OpEnd.opEnd_run (depth := 8) (at_.enter held.kept.frame needs.next (by omega)
    (by decide) (canonical (k := 527) (by decide))) needs.next needs.user le_rfl
    (held.kept.passes at_ (by omega) (by decide) source)
    (held.kept.bytes at_ (by omega) source stored) plan.order.2 given.bound base total cursor)
    fun u ⟨back, value, effect⟩ => ?_
  exact next u ⟨at_.back back, value, miss, held.join (held.kept.rebase.called at_ (by omega)
    effect (of_decide_eq_true rfl) (by decide)), plan⟩

/-- From every test the loop returns the result of the rule. -/
theorem Testing.returns (now : Testing p H sp g depth I start first link src pat buf code pattern
      cap pos out changed s) (needs : Needs p lib H depth I start) (some : pattern ≠ [])
    (given : Given p H ⟨sp, depth, layout.top⟩ first src pat code pattern cap)
    (back : link.toNat < 2 ^ 47) :
    Served p lib (Done p H sp g depth I start first link src code pattern cap) s := by
  induction left : code.length - pos using Nat.strong_induction_on
    generalizing pos out changed s with
  | _ left ih =>
  obtain ⟨run, tests, held, plan⟩ := now
  have deep := needs.deep
  have bound := given.bound
  have fits := given.fits
  have order := plan.order.2
  have positive := List.length_pos_iff.mpr some
  -- The rest of the pass after a failed test.
  have failed {t : State} (run : Runs (here + 498) sp g t)
      (regs : Compared code.length pattern.length pos changed t.regs)
      (no : (t.regs 0).truncate 8 = 0) (miss : ¬pattern <+: code.drop pos)
      (held : Held p H sp g depth I start first buf code.length out
        (testing buf code.length out.length pos changed ++
          args link src code.length cap pat pattern.length) t.mem) :
      Served p lib (Done p H sp g depth I start first link src code pattern cap) t := by
    refine ask run regs no miss held plan needs given fun u asked => ?_
    cases step : Spend.nextCursor code pos with
    | none => exact asked.finish needs given back step
    | some next =>
    have bounds := Spend.nextCursor_bounds step
    obtain ⟨run, value, miss, held, plan⟩ := asked
    rw [step] at value
    refine .block (advance held.kept needs.code needs.user run value (by omega))
      fun v ⟨run, loads, mem⟩ => ?_
    refine Copying.append (cut := pos) (out := out) (changed := changed) (buf := buf)
      ⟨run, loads, ?_, plan.advance miss step⟩ needs given fun w now => ih _ (by omega) now rfl
    rw [mem]
    exact { held with kept := held.kept.forget fun q mem => List.mem_append_right _ mem }
  refine .block (test held.kept.rebase needs.code needs.user (by omega) run tests
    ⟨order, fits, given.limit⟩ given.small) fun t ⟨q, k, branch⟩ => ?_
  have held := held.join k
  by_cases room : pattern.length ≤ code.length - pos
  swap
  · rw [ite_eq_right room] at branch
    obtain ⟨run, rfl, regs, no⟩ := branch
    refine failed run regs no (fun hit => room ?_) held
    have le := hit.length_le
    rwa [List.length_drop] at le
  rw [ite_eq_left room] at branch
  obtain ⟨at_, leftAt, rightAt, count⟩ := branch
  have size : (Spend.scriptChunk code pos (pos + pattern.length)).length = pattern.length := by
    rw [Spend.scriptChunk_length (by omega), Nat.add_sub_cancel_left]
  obtain ⟨source, bytes⟩ := piece (cut := pos) (pos := pos + pattern.length)
    (held.kept.source given.source)
    (fun i hi => (held.kept.same given.source i hi).trans (given.stored i hi))
    ⟨by omega, by omega⟩ fits
  refine held.kept.rebase.compare needs.compares at_ needs.equal needs.body (by omega)
    (canonical (k := 466) (by decide)) leftAt rightAt (by rw [count, size]) (by omega) size.symm
    source (held.kept.source given.target) bytes
    (fun i hi => (held.kept.same given.target i hi).trans (given.bytes i hi))
    fun u run answer kept => ?_
  have held := held.join kept
  refine .block (compared held.kept needs.code needs.user run) fun v ⟨run, regs, same, mem⟩ => ?_
  rw [← same] at answer
  rw [← mem] at held
  by_cases hit : pattern <+: code.drop pos
  swap
  · rw [ite_eq_right (mt occurs.mp hit)] at answer
    exact failed run regs answer hit held
  rw [ite_eq_left (occurs.mpr hit)] at answer
  refine .block (Deletion.hit held.kept needs.code run regs answer) fun w ⟨run, tests, mem⟩ => ?_
  refine ih _ (by omega) (pos := pos + pattern.length) (out := out) (changed := true)
    ⟨run, tests, ?_, plan.hit some hit⟩ rfl
  rw [mem]
  exact { held with kept := held.kept.forget fun q mem => (by
    simp only [List.cons_append, List.mem_cons] at mem ⊢
    tauto) }

end BtcLean.Impl.ISA.X86.Deletion

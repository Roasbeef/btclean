import BtcLean.Impl.ISA.X86.GoShortened
import BtcLean.Impl.ISA.X86.SeparatorLoop

/-!
  # The separator filter of btcd on x86-64

  calcSignatureHash calls removeOpcodeRaw to drop every OP_CODESEPARATOR from
  the script code.

  Checked claims:
  * For every script code that parses, the linked routine returns the result
    of the Script rule removeCodeSeparators.
  * The result is the slice of the caller, or it lies in one new buffer.
  * The routine changes only its frame, the argument slots and this buffer.
-/

namespace BtcLean.Impl.ISA.X86.Separators

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (removeCodeSeparators)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link src : Word}
  {depth cap pos : Nat} {I : Word → Prop} {start first : Memory}
  {code out : List UInt8} {changed : Bool} {s : State}

/-- The state after the return, in terms of the frame. -/
private def Done (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link src : Word) (code : List UInt8) (cap : Nat) (t : State) : Prop :=
  Runs link (sp + word 200) g t ∧
    Shortened p H src code (removeCodeSeparators code) cap t.regs first t.mem ∧
    Kept p H layout sp g depth I start first [] (H.charge code.length) t.mem

/-- At the end of the script the loop returns the result of the rule. -/
private theorem Head.finish
    (head : Head p H sp g depth I start first link src code cap code.length out changed s)
    (needs : Needs p lib H depth I start) (back : link.toNat < 2 ^ 47)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src code cap) (some : code ≠ []) :
    Served p lib (Done p H sp g depth I start first link src code cap) s := by
  obtain ⟨buf, len, room, cost, loads, kept, output⟩ := head.slice
  have plan := head.plan
  have deep := needs.deep
  have bound := given.bound
  have fits := plan.room
  have positive := List.length_pos_iff.mpr some
  refine .block (invoke kept.rebase needs.code needs.user (by omega) head.run loads (by omega))
    fun t ⟨q, k1, at_, tokAt⟩ => ?_
  have k2 := kept.join k1
  refine .block (k1.exhausted needs.user at_ needs.next needs.tables deep (by decide) tokAt
    (by decide) (of_decide_eq_true rfl) (k2.source given.source)
    (fun i hi => (k2.same given.source i hi).trans (given.stored i hi)) bound rfl)
    fun u ⟨run, no, k3⟩ => ?_
  have k4 := kept.join k3
  have output := output.carry k3 fits
  cases changed with
  | false =>
    obtain ⟨rfl, rfl⟩ := output
    refine .block (unchanged k4 needs.code needs.user back run no)
      fun v ⟨run, ptr, size, room, mem⟩ => .done ⟨run, ?_, ?_⟩
    · rw [plan.kept, mem]
      exact ⟨size, fun i hi => by
        rw [ptr]
        exact (k4.same given.source i hi).trans (given.stored i hi), .inl ⟨rfl, ptr, room⟩⟩
    rw [mem]
    exact (k4.forget fun _ mem => by cases mem).weaken (Nat.zero_le _)
  | true =>
    obtain ⟨rfl, rfl, rfl, own, free, stored⟩ := output
    have new := New.of_owned own free
    refine .block (changed k4 needs.code needs.user back run no (new.ne_nil positive))
      fun v ⟨run, ptr, size, room, mem⟩ => .done ⟨run, ?_, ?_⟩
    · rw [← plan.last, mem]
      exact ⟨size, by rw [ptr]; exact stored, .inr ⟨code.length, fits, le_rfl, positive, room, by
        rw [ptr]
        exact new⟩⟩
    rw [mem]
    exact (k4.forget fun _ mem => by cases mem).weaken (by omega)

/-- From every state of the loop the routine returns the result of the rule. -/
private theorem Head.returns
    (head : Head p H sp g depth I start first link src code cap pos out changed s)
    (needs : Needs p lib H depth I start) (back : link.toNat < 2 ^ 47)
    (given : Given p H ⟨sp, depth, layout.top⟩ first src code cap) (some : code ≠ []) :
    Served p lib (Done p H sp g depth I start first link src code cap) s := by
  induction left : code.length - pos using Nat.strong_induction_on
    generalizing pos out changed s with
  | _ left ih =>
  rcases head.plan.inside.eq_or_lt with rfl | lt
  · exact head.finish needs back given some
  exact head.pass needs given lt fun t pos' _ _ more head => ih _ (by omega) head rfl

/-- Every run of removeOpcodeRaw returns the script without its separators. -/
theorem removeSeparators_run {d : Nat}
    (enter' : GoEnter p H depth 40 here btcdAMD64RemoveOpcodeRaw I start s)
    (needs : Needs p lib H d I start) (deep : 192 + d ≤ depth)
    (given : Given p H ⟨s.regs 4, depth, 40⟩ s.mem src code cap) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word code.length) (room : s.regs 1 = word cap)
    (op : (s.regs 7).truncate 8 = (171 : BitVec 8)) :
    Served p lib (fun t => Back s t ∧
      Shortened p H src code (removeCodeSeparators code) cap t.regs s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge code.length) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (Nat.le_add_right 192 d).trans deep
  have kept := Kept.opening (L := layout) (d := d) enter' deep (by decide)
  have top : s.regs 4 - word 192 + word 192 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 192 + word 200 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 192 + word 192) (s.regs 14) s := by
    rw [top]
    exact enter'.run
  by_cases some : code = []
  · subst some
    refine .block (empty kept needs.code needs.user run enter'.canonical ptr len)
      fun t ⟨run, r0, r3, r1, kept⟩ => .done ⟨by rwa [up] at run, ?_, ?_⟩
    · rw [removeCodeSeparators]
      exact ⟨r3, fun i hi => absurd hi (Nat.not_lt_zero i), .inl ⟨rfl, r0, r1.trans room⟩⟩
    exact (Kept.close enter' kept low).weaken (Nat.zero_le _)
  have positive := List.length_pos_iff.mpr some
  have bound := given.bound
  have inner : Given p H ⟨s.regs 4 - word 192, d, layout.top⟩ s.mem src code cap :=
    { given with
      source := given.source.callee (k := 192) enter'.frame.held deep
        (show 192 + 8 + 32 ≤ 192 + 40 by decide) }
  refine .block (enter kept needs.code needs.user run ptr len room op (fun zero => by
    have value := congrArg BitVec.toNat zero
    rw [RV64.Deletion.word_value (by omega)] at value
    exact absurd value positive.ne')) fun t ⟨run, loads, kept⟩ => ?_
  refine ((Head.returns (changed := false) (out := [])
    ⟨run, ⟨0, 0, 0, 0, loads, kept, rfl, rfl⟩, .start given.parses⟩ needs enter'.canonical inner
    some).mono fun u ⟨run, out, kept⟩ => ⟨by rwa [up] at run, out, ?_⟩)
  exact Kept.close enter' kept low

end BtcLean.Impl.ISA.X86.Separators

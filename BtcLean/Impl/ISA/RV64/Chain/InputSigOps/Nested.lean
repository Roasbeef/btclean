import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Build
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Calls
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Held

/-!
# The witness program in the last push of an input

`CountWitnessSigOps` tests if the last push is a witness program.

Checked claims:

* `input_carry`: a step that only changes the stack in front of the vector for
  the data keeps the vector, the script and the saved registers.
* `inputNested`: the last push is not a program, or the function has the count
  of that program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {a b b' cell d s : Word} {c c' spent : Nat} {S : Word × Nat} {sig lock data program : List UInt8}
  {witness : List (List UInt8)} {flags : Flags} {m heap : Memory}

/-- The parts of the frame behind the vector for the program survive a step that
only changes the stack in front of them. -/
theorem input_carry {T : List (Word × Nat)} {k : Nat} {out : Memory}
    (taken : H.Owned m (r 2 - 4416#64) 4416)
    (saved : InputSaved p lib cell r heap)
    (held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 160#64) m spent data b c heap)
    (place : TempPlace p H (r 2 - 4416#64, 4416) m (r 2 - 136#64) data.length d heap)
    (step : Since H [] T k heap out) (still : Frozen p heap out)
    (parts : ∀ q ∈ T, Part q (r 2 - 4416#64, 4416) ∧ Apart q (r 2 - 160#64, 160)) :
    InputSaved p lib cell r out ∧
      HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 160#64) m (spent + k) data b c out ∧
      TempPlace p H (r 2 - 4416#64, 4416) m (r 2 - 136#64) data.length d out ∧
      readLE out (r 2 - 108#64) 4 = readLE heap (r 2 - 108#64) 4 := by
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have copy {x : Word} {n : Nat} (part : Part (x, n) (r 2 - 160#64, 160)) : Copy heap out x x n :=
    step.copy (taken_part mine (part.trans (by region))) fun q mem =>
      (parts q mem).2.mono_right part
  have ptr := copy (x := r 2 - 136#64) (n := 8) (by region)
  have size := copy (x := r 2 - 108#64) (n := 4) (by region)
  exact ⟨saved.copied still (copy (by region)), held.after step still taken (by region) (by simp)
    fun q mem => .inl ⟨(parts q mem).1, (parts q mem).2.mono_right (by region)⟩,
    place.after step fun _ => by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The test of the last push. -/
theorem inputNested (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (few : spent ≤ 2 * sig.length)
    (short : data.length ≤ sig.length) (at_ : InputPlaced p lib H cell r data m spent b c d u heap)
    (script : TempScript p H (r 2 - 136#64) data d heap) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 424#64, u, heap⟩ fun t =>
      (witnessProgram? data = none ∧ t.pc = coreRV64CountWitnessSigOpsBase + 498#64 ∧
        InputHeld p lib H cell r m spent [] data 0#64 0 b c d t.regs t.mem) ∨
      ∃ v program b' c', witnessProgram? data = some (v, program) ∧
        t.pc = coreRV64CountWitnessSigOpsBase + 446#64 ∧
        t.regs 10 = BitVec.ofNat 64 (witnessSigOps v program witness % 2 ^ 32) ∧
        InputHeld p lib H cell r m (3 * sig.length + (witness.getLast?.getD []).length) program data
          b' c' b c d t.regs t.mem := by
  obtain ⟨⟨u2, u8, u9, u18, u21, kept⟩, u10, saved, empty, held, place, off⟩ := at_
  have taken := site.taken
  have stack := site.stack
  have limit : data.length < 2 ^ 30 := (short.trans site.sigSmall).trans_lt (by decide)
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have temp := place.held (by region) held.since script limit
  have code' := saved.code .countWitnessSigOps
  have emptyAt := fun _ : Unit => empty
  rv_run code'
  have room' : ∃ k, H.room heap (k + data.length) := by
    obtain ⟨k, all⟩ := site.room
    refine ⟨k, held.since.room _ (room_fewer (n := lock.length + 3 * sig.length +
      (witness.getLast?.getD []).length - data.length - spent) ?_)⟩
    unfold inputCost at all
    rwa [show k + data.length + spent + (lock.length + 3 * sig.length +
      (witness.getLast?.getD []).length - data.length - spent) =
        k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  have away : Apart (r 2 - 4400#64, 4204) (d, data.length) :=
    (place.off (by region) (by region)).symm
  obtain ⟨w, regs⟩ : ∃ w : Nat → Word, w = Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put u 12
    (r 2 + 18446744073709551432#64)) 11 (r 2 + 18446744073709551416#64)) 1 6588586#64 := ⟨_, rfl⟩
  rw [← regs]
  have w1' : w 1 = coreRV64CountWitnessSigOpsBase + 432#64 := by subst regs; rfl
  have w1 : (w 1).toNat % 2 = 0 := by rw [w1']; decide
  have w2 : w 2 = r 2 - 208#64 := by subst regs; rv_fact
  have w10 : w 10 = r 2 - 136#64 := by subst regs; rv_fact
  have w11 : w 11 = r 2 - 200#64 := by subst regs; rv_fact
  have w12 : w 12 = r 2 - 184#64 := by subst regs; rv_fact
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  refine leads_handed (leads_isWitnessProgram saved.host saved.code cover (input_program (r := r)
    stack mine empty.first temp (by region) away room' w1 w2 w10 w11 w12)) keep ?_
  intro q out top keep' _ back fixed
  rw [w1']
  have q2 : q 2 = r 2 - 208#64 := top.trans w2
  have q8 : q 8 = r 2 - 184#64 := by subst regs; rv_fact
  have q9 : q 9 = r 12 := by subst regs; rv_fact
  have q18 : q 18 = cell := by subst regs; rv_fact
  have q21 : q 21 = r 2 - 200#64 := by subst regs; rv_fact
  have kept : Keeps [3, 4, 26, 27] q r := by subst regs; rv_keeps
  clear regs keep' w1
  unfold programRanges at back
  rw [w2, w11, w12, show r 2 - 208#64 - 4192#64 = r 2 - 4400#64 by rw [BitVec.sub_sub]; rfl] at back
  have size : readLE heap (r 2 - 108#64) 4 = BitVec.ofNat 64
      (if data.length ≤ 28 then data.length else data.length + 29) := by
    have := script.size
    rv_fact
  rcases back with ⟨no, q10, changes⟩ | ⟨v, program, b', c', yes, q10, version, vector, fresh, step⟩
  · have part : Part (r 2 - 4400#64, 4192) (r 2 - 4416#64, 4416) := by region
    have empty := vector_still empty (changes_copy changes (by simpa using by region))
    have step := Since.changes (H := H) changes (by simpa using taken_part mine part)
    obtain ⟨saved, held, place, size'⟩ := input_carry taken saved held place step fixed
      (by simpa using ⟨part, by region⟩)
    have none_ {x : Word} {n : Nat} : Apart (0#64, 0) (x, n) := fun _ hit =>
      absurd hit (Nat.not_lt_zero _)
    have code' := saved.code .countWitnessSigOps
    clear changes fixed temp script emptyAt
    replace emptyAt := fun _ : Unit => empty
    clear empty
    rv_run code' 498
    exact .done (.inl ⟨no, rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved,
      ⟨emptyAt (), fun x hit => absurd hit (Nat.not_lt_zero _), held.since, held.same⟩,
      held.vector, held.fresh, place, size'.trans size, off, none_, none_⟩)
  · have inside : ∀ x ∈ [(r 2 - 200#64, 4), (r 2 - 184#64, 24), (r 2 - 4400#64, 4192)],
        Part x (r 2 - 4416#64, 4416) ∧ Apart x (r 2 - 160#64, 160) := by
      simpa using ⟨⟨by region, by region⟩, ⟨by region, by region⟩, by region, by region⟩
    have offData := fresh.apart held.vector.taken
    have offPlace := fresh.apart (place.used held.since)
    replace fresh := fresh.since held.since
    obtain ⟨saved, held, place, size'⟩ := input_carry taken saved held place step fixed inside
    replace size := size'.trans size
    have program_ : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m (spent + data.length)
      program b' c' out := ⟨vector, fresh, held.since, held.same⟩
    clear fixed step temp script emptyAt empty size'
    have small := (program_rest yes).2.2.1
    have code' := saved.code .countWitnessSigOps
    have vectorAt := fun _ : Unit => held
    clear held
    rv_run code'
    rv_run code'
    refine leads_branch (fun null => absurd null (saved.host.live (a := r 12)
      (by have := site.items.header.shown; region))) fun _ => ?_
    rv_run code'
    rw [sext_word (by omega)]
    refine inputItem cover site saved program_ (by omega) small (x := 6588600#64) (by rv_fact)
      (by decide) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) ?_
    intro w' fin w2 kept' w10 step fixed _ program_
    have inside : ∀ x ∈ [(r 2 - 4416#64, 4208)],
        Part x (r 2 - 4416#64, 4416) ∧ Apart x (r 2 - 160#64, 160) := by
      simpa using ⟨by region, by region⟩
    obtain ⟨saved, held, place, size'⟩ := input_carry taken saved (vectorAt ()) place step fixed
      inside
    refine .done (.inr ⟨v, program, b', c', yes, rfl, w10, w2, by rv_fact, by dsimp only; rv_keeps,
      saved, { program_ with since := program_.since.less (by omega) }, held.vector, held.fresh,
        place,
      size'.trans size, off, offData, offPlace⟩)

end BtcLean.Impl.ISA.RV64.Chain

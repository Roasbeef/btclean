import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Calls
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Start
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Enter
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The witness program of the spent output

`CountWitnessSigOps` first tests if the script of the spent output is a witness
program.

Checked claims:

* `inputDirect`: the function has the count of the program, or it goes on with
  the test for a script hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d s : Word} {program sig lock data : List UInt8} {witness : List (List UInt8)}
  {flags : Flags} {v c n cost spent : Nat} {m mid heap : Memory}

/-- The function looks at a script hash output. The vector for the program has
no block. -/
def InputOther (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (lock : List UInt8) (s : Word) (m : Memory) : State → Prop :=
  Reached (coreRV64CountWitnessSigOpsBase + 180#64) fun u heap => InputRegs cell r u ∧
    u 19 = r 10 ∧ u 20 = r 11 ∧ InputSaved p lib cell r heap ∧
    HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m 0 [] 0#64 0 heap ∧
    HeldScript p H (r 11) lock s heap

set_option maxRecDepth 65536 in
/-- The test of the script of the spent output. -/
theorem inputDirect (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) {t : State}
    (now : InputReady p lib cell r m t) :
    Leads p lib t fun t => (∃ v program, witnessProgram? lock = some (v, program) ∧
      InputCounted p lib H cell r m (witnessSigOps v program witness)
        (lock.length + (witness.getLast?.getD []).length) t) ∨
      witnessProgram? lock = none ∧ InputOther p lib H cell r lock s m t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, ⟨u2, u8, u9, u18, u21, kept⟩, u19, u20, saved, old⟩ := now
  dsimp only at at_ u2 u8 u9 u18 u21 kept u19 u20 saved old
  subst at_
  have stack := site.stack
  have taken := site.taken
  have offLock := site.offLock
  have offText := site.offText
  have code' := saved.code .countWitnessSigOps
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 184#64, 24)] heap mid ∧
    readLE mid (r 2 - 184#64) 8 = 0#64 ∧ readLE mid (r 2 - 176#64) 8 = 0#64 ∧
    readLE mid (r 2 - 168#64) 8 = 0#64) ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, one, two, three⟩
  have part : Part (r 2 - 184#64, 24) (r 2 - 4416#64, 4416) := by region
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied still (changes_copy stores (by simpa using by region))
  have since : Since H [] [(r 2 - 4416#64, 4416)] 0 m mid :=
    Since.changes (old.trans (changes_parts stores (by simpa using part))) (by simpa using taken)
  have same : Frozen p m mid := (changes_frozen old (by simpa using stack.write)).trans still
  have lockAt := site.lockAt.after since (by simpa using offLock) (by simpa using offText)
  have held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m 0 [] 0#64 0 mid :=
    ⟨vector_empty one (by rv_fact) (by rv_fact), fun x hit => absurd hit (Nat.not_lt_zero _),
      since, same⟩
  clear stores still old
  have mine := since.owned taken
  have host := saved.host
  have code := saved.code
  obtain ⟨w, regs⟩ : ∃ w : Nat → Word, w = Btcd.RiscV.put (Btcd.RiscV.put (Btcd.RiscV.put
    (Btcd.RiscV.put u 12 (r 2 + 18446744073709551432#64)) 11 (r 2 + 18446744073709551416#64)) 10
      (r 11)) 1 6588258#64 := ⟨_, rfl⟩
  rw [← regs]
  have w1 : (w 1).toNat % 2 = 0 := by subst regs; rv_fact; decide
  have w1' : w 1 = coreRV64CountWitnessSigOpsBase + 104#64 := by subst regs; rfl
  have w2 : w 2 = r 2 - 208#64 := by subst regs; rv_fact
  have w10 : w 10 = r 11 := by subst regs; rv_fact
  have w11 : w 11 = r 2 - 200#64 := by subst regs; rv_fact
  have w12 : w 12 = r 2 - 184#64 := by subst regs; rv_fact
  have call : ProgramSite p H w lock s mid := by
    refine input_program stack mine one lockAt (offLock.mono (by region))
      (offText.mono (by region)) ?_ w1 w2 w10 w11 w12
    obtain ⟨k, all⟩ := site.room
    refine ⟨k + 3 * sig.length + (witness.getLast?.getD []).length, since.room _ ?_⟩
    unfold inputCost at all
    rwa [show k + 3 * sig.length + (witness.getLast?.getD []).length + lock.length + 0 =
      k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  refine leads_handed (leads_isWitnessProgram host code cover call) keep ?_
  intro q out top keep' _ back fixed
  rw [w1']
  have q2 : q 2 = r 2 - 208#64 := top.trans w2
  have q8 : q 8 = r 2 - 184#64 := by subst regs; rv_fact
  have q9 : q 9 = r 12 := by subst regs; rv_fact
  have q18 : q 18 = cell := by subst regs; rv_fact
  have q19 : q 19 = r 10 := by subst regs; rv_fact
  have q20 : q 20 = r 11 := by subst regs; rv_fact
  have q21 : q 21 = r 2 - 200#64 := by subst regs; rv_fact
  have kept : Keeps [3, 4, 26, 27] q r := by subst regs; rv_keeps
  clear regs keep' w1 w10 host code
  unfold programRanges at back
  rw [w2, w11, w12, show r 2 - 208#64 - 4192#64 = r 2 - 4400#64 by rw [BitVec.sub_sub]; rfl] at back
  rcases back with ⟨no, q10, changes⟩ | ⟨v, program, b, c, yes, q10, version, vector, fresh, step⟩
  · have part : Part (r 2 - 4400#64, 4192) (r 2 - 4416#64, 4416) := by region
    have step := Since.changes (H := H) changes (by simpa using taken_part mine part)
    have saved := saved.copied fixed (changes_copy changes (by simpa using by region))
    have held := held.after step fixed taken (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    have lockAt := lockAt.after step (by simpa using offLock.mono (by region))
      (by simpa using offText.mono (by region))
    clear changes fixed step call one two three
    have code' := saved.code .countWitnessSigOps
    rv_run code'
    exact .done (.inr ⟨no, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by dsimp only; rv_keeps⟩, by rv_fact, by rv_fact, saved, held, lockAt⟩)
  · refine .mono ?_ fun _ done => .inl ⟨v, program, yes, done⟩
    have fresh := fresh.since since
    have inside : ∀ x ∈ [(r 2 - 200#64, 4), (r 2 - 184#64, 24), (r 2 - 4400#64, 4192)],
        Part x (r 2 - 4416#64, 4416) := by simpa using ⟨by region, by region, by region⟩
    have saved := saved.copied fixed (keeps_copy step.keeps (taken_part mine (by region))
      (by simpa using ⟨by region, by region, by region⟩))
    have since := since.trans step (by simp) fun x mem => .inl ⟨_, .head _, inside x mem⟩
    have held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m lock.length program b c
        out := ⟨vector, fresh, since.less (by omega), same.trans fixed⟩
    clear fixed step call one two three lockAt mine vector fresh since inside
    have small := (program_rest yes).2.2.1
    have code' := saved.code .countWitnessSigOps
    rv_run code'
    rv_run code'
    refine leads_branch (fun null => absurd null (saved.host.live (a := r 12)
      (by have := site.items.header.shown; region))) fun _ => ?_
    rv_run code'
    rw [sext_word (by omega)]
    refine inputItem cover site saved held (by omega) small (x := 6588274#64) (by rv_fact)
      (by decide) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) ?_
    intro w fin w2 kept' w10 _ _ saved held
    have code' := saved.code .countWitnessSigOps
    rv_run code' 122
    exact .done ⟨rfl, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, _, _, _,
      held⟩

end BtcLean.Impl.ISA.RV64.Chain

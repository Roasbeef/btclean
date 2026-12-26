import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopProgramRun
import BtcLean.Impl.ISA.RV64.LoopScripts
import BtcLean.Impl.ISA.RV64.LoopTapSpend
import BtcLean.Impl.ISA.RV64.LoopWhole

/-!
  # Execute for a spend by a tapscript on RV64

  The input script is empty, so the engine starts at the output script. It puts the output
  key on the stack. Then Step calls verifyWitnessProgram, and the loop runs the tapscript.

  Checked claims:
  * `tap_runs`: from any place in the output script the loop returns nil if and only if the
    rule accepts.
  * `execute_tap`: Execute returns nil if and only if `verifyScript` accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext verifyScript)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {link prog wit : Word} {I : Word → Prop}
  {key control script : List UInt8} {items : List Item} {inputs : List (List UInt8)}
  {spend : SpendContext} {S : Scripts} {s : State}
  {i room cap below e_ fee most more small depth fee' turn copy : Nat}

/-- The rule after the run of the output script. -/
def TapLeft (ctx : Script.Context) (spend : SpendContext) (witness inputs : List (List UInt8))
    (script : List UInt8) : Except Script.ScriptError (List (List UInt8)) → Prop
  | .ok stack => TapRule ctx spend witness inputs script stack
  | .error _ => False

/-- The loop runs the output script and then the tapscript. -/
theorem tap_runs (K : StepNeeds j lib) (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib small depth fee' turn copy)
    (steps : ∀ o arr text size, arr.toNat % 8 = 0 →
      StepNeeds (j.leaf o spend (items.map Item.bytes).reverse most arr text size script) lib)
    (T : TapSpend j lib w spend I i prog key wit items inputs control script room cap below e_ fee
      most more copy s.mem) (h : Round j w link s) (old : j.ctx.sigVersion ≠ .tapscript)
    (inside : w.pos < j.ctx.script.length) (top : 48 ≤ w.a.top)
    (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) :
    Served j.p lib (Over j w link (spareRows j.pl cap ++ stretchWords j w)
      (TapLeft j.ctx spend (items.map Item.bytes).reverse inputs script
        ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.ready
  have rich := T.rich
  unfold tapBudget at rich
  refine (runs K N (by omega) (by omega) inside h).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · refine .done ((broke.exits (good := False) id).wider
      (fun q one => List.mem_append_right _ one) ?_)
    rw [bad]
    exact Iff.rfl
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, done, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have T1 := T.went ready went
  have rich1 := T1.rich
  unfold tapBudget at rich1
  rw [← sameA] at top sp1 keeps hold
  rw [← sameG] at g1
  refine (tap_exits N C Q steps T1.at_.input rfl T1.at_.fields T1.at_.free ready1 old done top
    closed
    last tap kind T1.asked T1.sub T1.guard T1.early T1.parsed T1.base T1.null T1.short T1.weight
    rich1 sp1 g1 five keeps hold).mono fun u L => ?_
  rw [result]
  exact L.back went

/-- Execute runs the output script and the tapscript and returns the verdict of
`verifyScript`. -/
theorem execute_tap (two : j.pl.count = 2) (first : j.pl.index ≤ 1)
    (N : StepNeeds (Job.at_ j S 1) lib) (E : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (Q : VerifyNeeds j lib small depth fee' turn copy)
    (steps : ∀ o arr text size, arr.toNat % 8 = 0 → StepNeeds ((Job.at_ j S 1).leaf o spend
      (items.map Item.bytes).reverse most arr text size script) lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) (tap : j.pl.tap = 0)
    (output : (S 1).1 = 0x51 :: 0x20 :: key)
    (rules : j.ctx.sigVersion = .base ∧ j.ctx.flags.witness = true ∧ j.ctx.flags.taproot = true)
    (T : TapSpend (Job.at_ j S 1) lib w spend I i prog key wit items inputs control script room 2
      below e_ fee most more copy s.mem)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j S 1) w link s) :
    Served j.p lib (Returned j w link (verifyScript j.ctx.flags spend [] (0x51 :: 0x20 :: key)
      (items.map Item.bytes).reverse = .ok ()) s) s := by
  refine Served.block (h.starts own E.loop E.version top) fun u ⟨round, writes, saved⟩ => ?_
  have ready := h.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ready.frame.held.off_base off (by omega)
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, output]
    exact Nat.succ_pos _
  have e : Engine j.p w.I (Job.at_ j S 1).ctx (Job.at_ j S 1).pl s.mem := ready.holds.engine
  have fields : ∀ x, Hits ((Job.at_ j S 1).pl.vm + 384, 48) x → u.mem x = s.mem x :=
    fields_same e.read.1 (e.fixed ((Job.at_ j S 1).pl.vm + 416, 8) (by simp [fixedWords]))
      (fun x mem => away x (ready.frame.off x mem))
      (area_still (pl := (Job.at_ j S 1).pl) ready.holds away)
  have T' : TapSpend (Job.at_ j S 1) lib w spend I i prog key wit items inputs control script room 2
      below e_ fee most more copy u.mem := { T with
    at_ := T.at_.off two ready away
    asked := fun out one two_ => T.asked out
      (fun x mem => (one x mem).trans (away x (ready.frame.off x mem)))
      fun x hit => (two_ x hit).trans (fields x hit) }
  refine (tap_runs (j := Job.at_ j S 1) N (E.at_ first) C
    ⟨Q.code, Q.deep, Q.cached, Q.turns, Q.copies⟩ steps T' round (by
      change j.ctx.sigVersion ≠ _
      rw [rules.1]
      decide) inside top two tap ⟨rfl, mark⟩).bind fun t L => ?_
  rw [spareRows_full (pl := (Job.at_ j S 1).pl) two, List.nil_append] at L
  refine Served.block (returns (j := Job.at_ j S 1) own ready top writes round.ready saved L.pc
    L.stack L.thread L.verdict L.spent) fun _ done => .done
      ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  rw [fresh.1, fresh.2]
  have asked := T.asked s.mem (fun _ _ => rfl) fun _ _ => rfl
  have few : inputs.length ≤ 1000 := by
    obtain ⟨front, rest, eq, bytes⟩ := tap_rest asked.split rfl
    have := T.at_.input.few
    rw [← bytes, List.length_map]
    rw [eq, List.length_append] at this
    omega
  obtain ⟨⟨flags, version, checker, old⟩, base⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [base] at rules
  obtain ⟨rfl, segwit, taproot⟩ : version = .base ∧ _ := rules
  obtain ⟨st, ran, tail, eq⟩ := run_outputKey (flags := flags) asked.size checker
  change TapLeft { j.ctx with script := (S 1).1 } spend _ inputs script
    ((run { j.ctx with script := (S 1).1 } (S 1).1 (.initial [] 0)).map (·.stack)) ↔ _
  rw [output, base]
  dsimp only
  rw [ran]
  change TapRule _ spend _ inputs script st.stack ↔ _
  rw [eq]
  exact (tapscript_rule (ctx := ⟨flags, .base, checker, 0x51 :: 0x20 :: key⟩) asked.split T.early
    few
    asked.size segwit taproot).symm

end BtcLean.Impl.ISA.RV64.Loop

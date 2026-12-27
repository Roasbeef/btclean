import BtcLean.Impl.ISA.LoopDecidedRule
import BtcLean.Impl.ISA.RV64.LoopTapDecided
import BtcLean.Impl.ISA.RV64.LoopTapRun

/-!
  # Execute for a Taproot spend that runs no script on RV64

  Checked claims:
  * `decided_runs`: from any place in the output script the loop returns nil if and only if
    that script leaves a true item and verifyWitnessProgram accepts.
  * `execute_decided`: Execute returns nil if and only if `verifyScript` accepts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script.Interpreter (run)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext verifyScript verifyTaproot)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {link wit : Word} {key : List UInt8}
  {witness : List (List UInt8)}
  {spend : SpendContext} {S : Scripts} {s : State} {i count room price : Nat} {ok : Prop}

/-- The engine holds a Taproot output key and a witness. In each later memory with the same
inputs verifyWitnessProgram decides the spend, and accepts exactly if `ok` holds. -/
structure Decides (j : Job) (lib : Library) (w : Turn) (i : Nat) (wit : Word)
    (count room price : Nat) (ok : Prop) (m : Memory) : Prop where
  /-- verifyWitnessProgram may move the main stack to another table. -/
  freed : Freed j w
  /-- The transaction and the slice of the witness. -/
  input : InputSlice j.p j.pl.vm i wit count room w.I m
  /-- The engine has the output key. -/
  found : readLE m (j.pl.vm + 392) 8 ≠ 0
  /-- The list of scripts is full. -/
  free : Spare j w j.pl.count m
  /-- The stack. -/
  deep : 640 ≤ w.a.depth
  /-- The answer of the function. -/
  answer : ∀ (w' : Turn) (m' heap : Memory) (link : Word) (cost : Nat) (r : Nat → Word),
    w'.a = w.a → w'.g = w.g → (∀ x, w.I x → w'.I x) →
    Passing j w' (btcdRV64ExecuteLoopBase + word 40) link j.pl.count (turnWords j.pl) cost m'
      heap → TapCalled j w' m' heap →
    (∀ x, w.I x → heap x = m x) → (∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x) →
    r 1 = btcdRV64EngineStepBase + word 768 → r 2 = w.a.sp - word 256 → r 27 = w.g →
    (r 10 = j.pl.vm ∧ r 11 = wit ∧ r 12 = word count ∧ r 13 = word room) →
    price ≤ j.H.room heap →
    Served j.p lib (Answer j w' price ok heap) ⟨btcdRV64VerifyWitnessProgramBase, r, heap⟩
  /-- The heap. -/
  rich : 3 * j.H.charge 24 + price ≤ w.spare

/-- The rule after the run of the output script. -/
def DecidedLeft (ok : Prop) : Except Script.ScriptError (List (List UInt8)) → Prop
  | .ok stack => TopTrue false stack ∧ ok
  | .error _ => False

/-- The loop runs the output script, and then verifyWitnessProgram decides. -/
theorem decided_runs (K : StepNeeds j lib) (N : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (D : Decides j lib w i wit count room price ok s.mem) (h : Round j w link s)
    (old : j.ctx.sigVersion ≠ .tapscript) (inside : w.pos < j.ctx.script.length)
    (top : 48 ≤ w.a.top) (last : j.pl.count = j.pl.index + 1) (tap : j.pl.tap = 0)
    (kind : j.pl.index = 1 ∧ ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) :
    Served j.p lib (Over j w link ((j.pl.vm + 288, 24) :: stretchWords j w)
      (DecidedLeft ok ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack))) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.ready
  have rich := D.rich
  refine (runs K N (by omega) (by omega) inside h).bind fun t out => ?_
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · refine .done ((broke.exits (good := False) id).wider (fun q one => .tail _ one) ?_)
    rw [bad]
    exact Iff.rfl
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨pc1, sp1, g1, five, keeps, hold, ready1, done, cost, went⟩ := there
  dsimp only at pc1 sp1 g1 five keeps hold ready1 went
  subst pc1
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  have kept := (ready.stretch (loop_stretch went.spent)).1
  have fields := went.rest ready.toPrimed (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _)))
  have more : ∀ x, w.I x → w1.I x := fun x mem => (went.inputs x).mpr (.inl mem)
  have deep := D.deep
  rw [← sameA] at top sp1 keeps hold deep
  rw [← sameG] at g1
  have found : readLE m (j.pl.vm + 392) 8 ≠ 0 := by
    have := went.rest_read ready.toPrimed (o := 384) (k := 48) 392 8 (by simp [restWords, word])
      (by decide)
    exact this.trans_ne D.found
  refine (decided_exits (ok := ok) (D.freed.more more sameG) N C
    (D.input.steady fun x mem => ⟨more x mem, kept x mem⟩) (D.free.went ready.toPrimed went) ready1
    old done deep top closed last tap ⟨.inl ⟨kind.1, kind.2 _ _ ready1.extra⟩, found⟩
    (fun heap r P Q ret sp g args left => ?_) (by rw [sameS]; exact rich) sp1 g1 five keeps
    hold).mono fun u L => ?_
  · refine D.answer w1 m heap link _ r sameA sameG more P Q
      (fun x mem => (P.same x (more x mem)).trans (kept x mem))
      (fun x hit => (P.fields x hit).trans (fields x hit)) ret (by rw [← sameA]; exact sp)
      (by rw [← sameG]; exact g) args left
  rw [result]
  exact Over.back (ex := [(j.pl.vm + 288, 24)]) L went

/-- Execute runs the output script and returns the verdict of `verifyScript`. -/
theorem execute_decided (two : j.pl.count = 2) (first : j.pl.index ≤ 1)
    (N : StepNeeds (Job.at_ j S 1) lib) (E : EndNeeds j lib S)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) (tap : j.pl.tap = 0)
    (output : (S 1).1 = 0x51 :: 0x20 :: key) (size : key.length = 32)
    (rules : j.ctx.sigVersion = .base ∧ j.ctx.flags.witness = true ∧ j.ctx.flags.taproot = true)
    (D : Decides (Job.at_ j S 1) lib w i wit count room price ok s.mem)
    (rule : verifyTaproot j.ctx.flags spend witness key = .ok () ↔ ok)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j S 1) w link s) :
    Served j.p lib (Returned j w link (verifyScript j.ctx.flags spend [] (0x51 :: 0x20 :: key)
      witness = .ok ()) s) s := by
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
  have kept : ∀ x, w.I x → u.mem x = s.mem x := fun x mem => away x (ready.frame.off x mem)
  have D' : Decides (Job.at_ j S 1) lib w i wit count room price ok u.mem := { D with
    input := D.input.steady fun x mem => ⟨mem, kept x mem⟩
    found := by
      have := read_part fields (e.read.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
      rw [BitVec.add_assoc] at this
      exact this.trans_ne D.found
    free := by
      have free := D.free
      rw [show (Job.at_ j S 1).pl.count = 2 from two] at free ⊢
      exact free.off (need := 256) two ready.toPrimed away
    answer := fun w' m' heap link cost r a g more P Q one two_ => D.answer w' m' heap link cost r a
      g more P Q (fun x mem => (one x mem).trans (kept x mem))
        fun x hit => (two_ x hit).trans (fields x hit) }
  refine (decided_runs (j := Job.at_ j S 1) N (E.at_ first) C D' round (by
      change j.ctx.sigVersion ≠ _
      rw [rules.1]
      decide) inside top two tap ⟨rfl, mark⟩).bind fun t L => ?_
  refine Served.block (D.freed.returns (j := Job.at_ j S 1) own ready top writes round.ready saved
    L) fun _ done => .done
      ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  rw [fresh.1, fresh.2, verifyScript_taproot size rules.2.1 rules.2.2, rule]
  obtain ⟨⟨flags, version, checker, old⟩, base⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [base] at rules
  obtain ⟨rfl, -⟩ : version = .base ∧ _ := rules
  obtain ⟨st, ran, tail, eq⟩ := run_outputKey (flags := flags) size checker
  change DecidedLeft ok ((run { j.ctx with script := (S 1).1 } (S 1).1 (.initial [] 0)).map
    (·.stack)) ↔ _
  rw [output, base]
  dsimp only
  rw [ran]
  change TopTrue false st.stack ∧ ok ↔ _
  rw [eq]
  exact and_congr_left fun _ => ⟨And.left, fun yes => ⟨yes, nofun⟩⟩

end BtcLean.Impl.ISA.RV64.Loop

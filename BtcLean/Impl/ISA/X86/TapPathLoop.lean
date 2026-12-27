import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.X86.LoopSettled
import BtcLean.Impl.ISA.X86.TapPathTurn

/-!
  # The loop of Execute for a spend of a Taproot output on x86-64

  The loop runs the output script and then Step gets the verdict for the
  witness. The verdict can come from the key path, or from a script path that
  ends before its script runs. This is the last step of the spend, so the loop
  returns.

  Checked claims:
  * The loop returns nil exactly if the output script leaves a true item on
    top of the stack and the verdict is nil.
  * Execute returns the verdict of Script for the spend.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessTurn (Names)
open BtcLean.Script (SpendContext castToBool verifyScript verifyTaproot)
open BtcLean.Script.Interpreter (run)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w w' : Turn} {link prog wit : Word} {s : State}
  {m heap : Memory} {cost d i k low price room need : Nat} {S : Scripts} {items : List Item}
  {key : List UInt8} {V : Prop}

/-- The heap for the verdict and for the two checks of the stack. -/
def tapBudget (H : GoHeap) (low price : Nat) : Nat := 3 * H.charge 24 + low + price

/-- The facts on the spend survive the opcodes of the output script. -/
theorem TapGiven.went
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I m) {less : Nat}
    (h : Ready (j.under less) w m) (went : Went (j.under less) w w' cost m heap) :
    TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w'.I heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine G.kept (fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩)
    fun off one => went.rest_read h.toPrimed (o := 384) (k := 48) off 8 (by simp [restWords, word])
      ?_
  omega

/-- They survive stores to the stack area. -/
theorem TapGiven.area
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I m) {less : Nat}
    (h : Ready (j.under less) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine G.kept (fun x mem => ⟨mem, away x (h.frame.off x mem)⟩)
    fun off one => ?_
  have span : Span w.a.Off (j.pl.vm + word off) 8 :=
    (h.holds.engine_off h.frame).field off 8 (by omega)
  exact Taproot.read_kept away span

/-- From the end of the output script to the return of the loop. -/
theorem tap_exits (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (code : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram))
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I s.mem)
    (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2) (marked : readLE s.mem (j.pl.vm + 82) 1 = 0)
    (canonical : link.toNat < 2 ^ 47)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need ∧ 40 ≤ need ∧ need ≤ j.need)
    (rich : tapBudget j.H low price ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Loop.Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link [] (TopTrue false w.st.stack ∧ V) s.mem) s := by
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold tapBudget at rich
  have limit : readLE s.mem (j.pl.vm + 144) 8 = word (readLE s.mem (j.pl.vm + 144) 8).toNat := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have named : Names j.pl.vm prog key.length 1 _ s.mem :=
    ⟨G.names.1, G.names.2.1, G.names.2.2, limit⟩
  refine (WitnessTurn.asks N.toEndNeeds C h (fun _ mem => absurd mem List.not_mem_nil) top closed
    (.inl ⟨second.1, second.2, rfl⟩) marked G.input.sliced G.input.some.1 named canonical
    ⟨deep.1, deep.2.1⟩ (by omega) run self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, -, Y⟩
  · exact .done (broke.congr (iff_of_false id fun good => no good.1))
  have left := Y.between.spent.grown.room
  refine (Y.taps N G code second.2 rfl (by omega) deep.2.2 top canonical hold).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨no, broke⟩ | ⟨ok, obj, M⟩
  · exact .done (broke.over fun good => no good.2)
  exact .block (M.leaves N.toTurnCode (fun I m x => (C I m x).code) top canonical hold)
    fun q L => .done (L.congr (iff_of_true trivial ⟨yes, ok⟩))

/-- The loop runs the output script and then gets the verdict. -/
theorem tap_runs (E : StepNeeds j lib k) (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (code : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram))
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I s.mem)
    (h : Round j w link s) (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) (canonical : link.toNat < 2 ^ 47)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need ∧ 40 ≤ need ∧ need ≤ j.need)
    (rich : tapBudget j.H low price ≤ w.spare) :
    Served j.p lib (Over j w link []
      (Accepted ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack)) ∧ V) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have some' := rich
  unfold tapBudget at some'
  refine (runs_out E N.toTurnCode top (by omega) canonical inside h.approach).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact fun good => good.1))
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  rw [← sameS] at rich
  refine (tap_exits N C code (G.went ready went) ready1 top closed second (mark _ _ ready1.extra)
    canonical deep rich run1 self keeps hold).mono fun u L => (L.congr ?_).back went
  rw [result]
  exact Iff.rfl

/-- Execute returns nil exactly if Script accepts the spend of the Taproot output. -/
theorem execute_tap {ctx : SpendContext} (two : j.pl.count = 2)
    (E : StepNeeds (j.script S 1) lib k) (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (code : ∀ I m, j.extra I m →
      Linked j.p I m (btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram))
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (native : j.ctx.flags.witness = true) (active : j.ctx.flags.taproot = true)
    (base : j.ctx.sigVersion = .base ∧ j.ctx.checker = ctx.signatureChecker none none)
    (empty : (S 0).1 = []) (found : (S 1).1 = versionOneScript key)
    (G : TapGiven j.p lib j.H j.pl.vm i prog wit key items need room low price V w.I s.mem)
    (rule : verifyTaproot j.ctx.flags ctx (items.map Item.bytes).reverse key = .ok () ↔ V)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need ∧ 40 ≤ need ∧ need ≤ j.need)
    (rich : tapBudget j.H low price ≤ w.spare) (h : Called (j.script S 1) w link s) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s)
      s := by
  have first := h.ready
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, found, key_length G.size]
    decide
  refine (execute_over (j := j.script S 1) (N.script 1).toTurnCode own N.version top h
    .none fun u round away => (tap_runs (j := j.script S 1) E (N.script 1) C code
      (TapGiven.area (j := j.script S 1) G first away) round inside top ⟨rfl, two⟩ mark
      (by decide) deep rich).mono fun t L =>
        L.congr ?_).mono fun t done => ⟨done.run, done.verdict, done.spent⟩
  obtain ⟨rest, left⟩ := evalList_key (flags := j.ctx.flags) (spend := ctx) (text := (S 1).1) G.size
  rw [empty, found, tap_rule G.size native active, rule, fresh.1, fresh.2]
  refine and_congr_left fun _ => ?_
  have same : (j.script S 1).ctx =
      ⟨j.ctx.flags, .base, ctx.signatureChecker none none, (S 1).1⟩ := by
    change (⟨j.ctx.flags, j.ctx.sigVersion, j.ctx.checker, (S 1).1⟩ : Script.Context) = _
    rw [base.1, base.2]
  rw [same]
  change Accepted ((run _ ((S 1).1.drop 0) _).map _) ↔ _
  rw [List.drop_zero, found]
  rw [found, evalList] at left
  cases result : run ⟨j.ctx.flags, .base, ctx.signatureChecker none none, versionOneScript key⟩
      (versionOneScript key) (.initial [] 0) with
  | error e => rw [result] at left; cases left
  | ok st =>
    rw [result] at left
    have eq : st.stack = key :: rest := Except.ok.inj left
    change TopTrue false st.stack ↔ _
    rw [eq]
    simp [TopTrue]

end BtcLean.Impl.ISA.X86.WitnessTap

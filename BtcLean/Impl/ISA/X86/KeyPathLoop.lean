import BtcLean.Impl.ISA.LoopSteady
import BtcLean.Impl.ISA.X86.KeyPathTurn
import BtcLean.Impl.ISA.X86.LoopSettled

/-!
  # The loop of Execute for a spend by the key path of Taproot on x86-64

  The loop runs the output script and then Step checks the signature of the
  witness. This is the last step of the spend, so the loop returns.

  Checked claims:
  * The loop returns nil exactly if the output script leaves a true item on
    top of the stack and Script accepts the signature under the program.
  * Execute returns the same verdict.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.WitnessTurn (Names)
open BtcLean.Script (SpendContext castToBool verifyScript)
open BtcLean.Script.Interpreter (run)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w w' : Turn} {link prog wit : Word} {s : State}
  {m heap : Memory} {cost d d' k e fee most low room need : Nat} {S : Scripts} {items : List Item}
  {ctx : SpendContext} {key sig : List UInt8}

/-- Script accepts the signature of the witness. -/
abbrev Signed (ctx : SpendContext) (items : List Item) (key sig : List UInt8) : Prop :=
  ctx.checkSchnorrSignature (annex? (items.map Item.bytes).reverse) none sig key = .ok ()

/-- The heap for the check and for the two checks of the stack. -/
def keyBudget (H : GoHeap) (fee low : Nat) (items : List Item) : Nat :=
  3 * H.charge 24 + low + keyCost H fee (annex? (items.map Item.bytes).reverse)

/-- The facts on the spend survive the opcodes of the output script. -/
theorem KeyGiven.went (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w'.I heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine G.kept (e.fixed (j.pl.vm, 128) (.head _)) (fun x mem =>
    ⟨(went.inputs x).mpr (.inl mem), (h.stretch (loop_stretch went.spent)).1 x mem⟩)
    fun off one => went.rest_read h (o := 384) (k := 48) off 8 (by simp [restWords, word]) ?_
  omega

/-- They survive stores to the stack area. -/
theorem KeyGiven.area (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I m)
    (h : Ready (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I heap := by
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  refine G.kept (e.fixed (j.pl.vm, 128) (.head _)) (fun x mem => ⟨mem, away x (h.frame.off x mem)⟩)
    fun off one => ?_
  have span : Span w.a.Off (j.pl.vm + word off) 8 :=
    (h.holds.engine_off h.frame).field off 8 (by omega)
  exact Taproot.read_kept away span

/-- From the end of the output script to the return of the loop. -/
theorem key_exits (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (K : KeyNeeds j lib d' e fee most low)
    (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I s.mem)
    (h : Ready (j.under 256) w s.mem) (top : 64 ≤ w.a.top) (closed : w.st.conditions = [])
    (second : j.pl.index = 1 ∧ j.pl.count = 2) (marked : readLE s.mem (j.pl.vm + 82) 1 = 0)
    (active : j.ctx.flags.taproot = true) (canonical : link.toNat < 2 ^ 47)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need) (rich : keyBudget j.H fee low items ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Loop.Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (Over j w link (TopTrue false w.st.stack ∧ Signed ctx items key sig) s.mem)
      s := by
  have enough : w.spare ≤ j.H.room s.mem := by
    have : _ + w.spare ≤ j.H.room s.mem := h.enough
    omega
  unfold keyBudget at rich
  have limit : readLE s.mem (j.pl.vm + 144) 8 = word (readLE s.mem (j.pl.vm + 144) 8).toNat := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have named : Names j.pl.vm prog key.length 1 _ s.mem :=
    ⟨G.names.1, G.names.2.1, G.names.2.2, limit⟩
  refine (WitnessTurn.asks N C h top closed second marked G.input named canonical deep
    (by omega) run self keeps hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with ⟨no, broke⟩ | ⟨yes, v, heap, -, Y⟩
  · exact .done (broke.over fun good => no good.1)
  have left := Y.between.spent.grown.room
  refine (Y.taps N K G rfl marked active (by omega) top canonical hold).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨no, broke⟩ | ⟨ok, obj, M⟩
  · exact .done (broke.over fun good => no good.2)
  exact .block (M.leaves N.toTurnCode (fun I m x => (C I m x).code) top canonical hold)
    fun q L => .done (L.congr (iff_of_true trivial ⟨yes, ok⟩))

/-- The loop runs the output script and then checks the signature. -/
theorem key_runs (E : StepNeeds j lib k) (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (K : KeyNeeds j lib d' e fee most low)
    (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I s.mem)
    (h : Round j w link s) (inside : w.pos < j.ctx.script.length) (top : 64 ≤ w.a.top)
    (second : j.pl.index = 1 ∧ j.pl.count = 2)
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (active : j.ctx.flags.taproot = true) (canonical : link.toNat < 2 ^ 47)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need) (rich : keyBudget j.H fee low items ≤ w.spare) :
    Served j.p lib (Over j w link
      (Accepted ((run j.ctx (j.ctx.script.drop w.pos) w.st).map (·.stack)) ∧
        Signed ctx items key sig) s.mem) s := by
  have ready : Ready (j.under 256) w s.mem := h.step.ready
  have some' := rich
  unfold keyBudget at some'
  refine (runs_out E N.toTurnCode top (by omega) canonical inside h).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨e, bad, broke⟩ | ⟨w1, result, closed, there⟩
  · exact .done (broke.over (by rw [bad]; exact fun good => good.1))
  obtain ⟨run1, self, keeps, hold, ready1, pos1, cost, went⟩ := there
  obtain ⟨sameA, sameG, sameS⟩ := went.same
  rw [← sameA] at top run1 keeps hold
  rw [← sameG] at run1
  rw [← sameS] at rich
  refine (key_exits N C K (G.went ready went) ready1 top closed second (mark _ _ ready1.extra)
    active canonical deep rich run1 self keeps hold).mono fun u L => (L.congr ?_).back went
  rw [result]
  exact Iff.rfl

/-- Execute returns nil exactly if Script accepts the spend by the key path. -/
theorem execute_key (two : j.pl.count = 2) (E : StepNeeds (j.script S 1) lib k)
    (N : TurnNeeds j lib d S)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (K : KeyNeeds j lib d' e fee most low)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (mark : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0)
    (native : j.ctx.flags.witness = true) (active : j.ctx.flags.taproot = true)
    (base : j.ctx.sigVersion = .base ∧ j.ctx.checker = ctx.signatureChecker none none)
    (empty : (S 0).1 = []) (found : (S 1).1 = versionOneScript key)
    (G : KeyGiven j.p j.pl.vm ctx prog wit key sig items room most w.I s.mem)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need) (rich : keyBudget j.H fee low items ≤ w.spare)
    (h : Called (j.script S 1) w link s) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags ctx (S 0).1 (S 1).1 (items.map Item.bytes).reverse = .ok ()) s)
      s := by
  have first := h.ready
  have inside : w.pos < (S 1).1.length := by
    rw [fresh.2, found, key_length G.size]
    decide
  refine (execute_over (j := j.script S 1) (N.script 1).toTurnCode own N.version top h
    fun u round away => (key_runs (j := j.script S 1) E (N.script 1) C
      ⟨K.code, K.spend, K.tools, K.cached, K.deep⟩ (KeyGiven.area (j := j.script S 1) G first away)
      round inside top ⟨rfl, two⟩ mark active (by decide) deep rich).mono fun t L =>
        L.congr ?_).mono fun t done => ⟨done.run, done.verdict, done.spent⟩
  obtain ⟨rest, left⟩ := evalList_key (flags := j.ctx.flags) (spend := ctx) (text := (S 1).1) G.size
  rw [empty, found, key_rule G.size G.shape native active, fresh.1, fresh.2]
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

end BtcLean.Impl.ISA.X86.WitnessKeyPath

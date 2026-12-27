import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.X86.ConstructRun
import BtcLean.Impl.ISA.X86.OpCheckSigBlocks
import BtcLean.Impl.ISA.X86.OpCheckSigNeeds
import BtcLean.Impl.ISA.X86.WitnessInputs

/-!
  # The paths of btcd's CHECKSIG opcode on x86-64

  This joins the blocks of opcodeCheckSig after the two pops with the
  constructor of the verifier and with errors.As. The verify method is a
  premise, because btcd has one for legacy scripts and one for version-zero
  witness programs.

  Checked claims:
  * If the verify method gives the ECDSA verdict, the opcode answers what the
    Script rule for one ECDSA signature check says: true, false or the DER
    error.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (checkSigAnswer derFault derFault_answer parsed DerFailure)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args Issue Outcome parseCost construct_run keyEncoding_run)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth fee hashFee checkFee askFee index cost : Nat} {I : Word → Prop} {start first : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {version : Script.SigVersion} {w : Bool}
  {C : Word → Prop}

/-- The opcode knows that the check is `bit`. Most runs reach a common test of
the result byte. An empty signature has its own path, and there the opcode
pushes false without a test. -/
def Verdict (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Args) (link : Word) (sig : List UInt8) (bit : Bool) (cost : Nat)
    (t : State) : Prop :=
  (Tested sp g q sig (if bit then 1 else 0) t ∨
    Runs (here + 2793) sp g t ∧ sig = [] ∧ bit = false) ∧
  Kept p H layout sp g depth I start first (saved q link sig) cost t.mem

/-- The opcode has returned a script error. -/
def Rejected (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link : Word) (failure : DerFailure) (cost : Nat) (t : State) : Prop :=
  Runs link (sp + word 1064) g t ∧
    Outcome p H (some failure) (t.regs 0) (t.regs 3) first t.mem ∧
    Kept p H layout sp g depth I start first [] cost t.mem

/-- The opcode either knows the verdict or has returned a script error. -/
def Answered (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Args) (link : Word) (flags : Script.Flags) (sig : List UInt8)
    (answer : Except Script.ScriptError Bool) (cost : Nat) (t : State) : Prop :=
  match answer with
  | .ok bit => Verdict p H sp g depth I start first q link sig bit cost t
  | .error _ => ∃ failure, derFault flags sig = some failure ∧
      Rejected p H sp g depth I start first link failure cost t

/-- After an error of the constructor the opcode returns a script error, or
the answer is false. -/
def Failed (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Args) (link : Word) (sig : List UInt8) (kind : Spend.Parsed)
    (cost : Nat) (t : State) : Prop :=
  match kind with
  | .encoding failure => Rejected p H sp g depth I start first link failure cost t
  | _ => Verdict p H sp g depth I start first q link sig false cost t

/-- The path of an empty signature. -/
private theorem empty_run
    (h : Kept p H layout sp g depth I start first
      ((352, 8, word ([] : List UInt8).length) :: popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (given : Facts p H ⟨sp, depth, layout.top⟩ first q cur flags script [] key index C)
    (run : Runs (here + 2743) sp g s) (at_ : s.regs 9 = q.vm) :
    Served p lib (Verdict p H sp g depth I start first q link [] false 0) s := by
  have user := needs.user
  have some' := needs.deep
  obtain ⟨d, deep, build⟩ := needs.build
  obtain ⟨e, _, checks⟩ := build.parser.checks
  refine Served.block (empty h needs.code user some' run at_) fun t ⟨m, h1, at1, t0, t1⟩ => ?_
  have k1 := h1.entered at1 some'
  have g1 := given.after k1
  have flagsAt := h1.passes at1 deep (slots := 40) (by decide)
    (given.after h1).flagsAt.1
  refine (keyEncoding_run (at1.enter h1.frame checks.key deep (by decide) (by decide)) checks
    (by omega) t1 (by rw [t0]; exact flagsAt) (by rw [t0]; exact g1.flagsAt.2)).bind
    fun u ⟨back, out, effect⟩ => ?_
  have h2 := h1.called at1 some' effect (of_decide_eq_true rfl) (by decide)
  exact Served.block (pass needs.code h2 (at1.back back) out.1) fun v ⟨run, mem_⟩ =>
    .done ⟨.inr ⟨run, rfl, rfl⟩, by rw [mem_]; exact h2⟩

/-- A signature that the parsers refuse does not verify. -/
private theorem refused (code : List UInt8)
    (failed : (Spend.keyParses key && Spend.signatureParses sig.dropLast) = false) :
    ctx.checkEcdsa sig key code version = false := by
  unfold SpendContext.checkEcdsa
  cases sig.getLast? with
  | none => rfl
  | some method =>
    dsimp only
    split
    · rfl
    refine Spend.verifyEncoded_of_failed_parse ?_
    cases kind : Spend.keyParses key with
    | false => exact .inl rfl
    | true => exact .inr (by rwa [kind, Bool.true_and] at failed)

/-- From the constructor's error to the answer. A script error returns, and any
other error makes the answer false. The memory `mid` is the one at the return
of the constructor. -/
private theorem failed_run {mid : Memory} {tag value : Word} {kind : Spend.Parsed}
    (before : Kept p H layout sp g depth I start first (saved q link sig) cost mid)
    (h : Kept p H layout sp g depth I start mid (saved q link sig) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 2214) sp g s) (tagAt : s.regs 7 = tag)
    (valueAt : s.regs 6 = value) (f : GoFrame p H ⟨sp, depth, layout.top⟩ g I start first)
    (issue : Issue p H kind tag value first mid) (bad : kind ≠ .ready)
    (room : H.charge 24 + askFee ≤ H.room mid) :
    Served p lib (Failed p H sp g depth I start first q link sig kind
      (cost + (H.charge 24 + askFee))) s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  refine Served.block (make h code user some' run tagAt valueAt) fun t ⟨m, h1, at1, t0⟩ => ?_
  obtain ⟨d, deep, targets⟩ := needs.targets
  refine Kept.target targets h1 at1 needs.make deep (by decide) needs.type t0 (by omega)
    (of_decide_eq_true rfl) (by decide) fun u run1 h2 own new => ?_
  refine Served.block (ask h2 code user some' run1) fun v ⟨at2, v0, v3, v1, v7⟩ => ?_
  obtain ⟨d', deep', classifies⟩ := needs.classifies
  have known : KnownError p H ⟨v.regs 4, d', 40⟩ v.mem (v.regs 0) (v.regs 3) := by
    rw [v0, v3]
    cases kind with
    | encoding failure =>
      exact .inl ⟨issue.1, issue.2.1, h2.passes at2 deep' (by decide)
        (h2.source (.owned (issue.2.2.1.owned f)))⟩
    | malformed => exact .inr issue
    | ready => exact absurd rfl bad
  refine Kept.classify classifies h2 at2 needs.ask deep' (by decide) needs.pointer known v1 v7 own
    new.free (by omega) (of_decide_eq_true rfl) (by decide) fun w run2 bit h3 => ?_
  rw [v0] at bit
  have total : cost + (0 + H.charge 24 + askFee) ≤ cost + (H.charge 24 + askFee) := by omega
  cases kind with
  | encoding failure =>
    refine Served.block (raise h3 code user canonical run2 (by rw [bit, issue.1]; rfl))
      fun x ⟨run3, x0, x3, mem_⟩ => .done ⟨run3, ?_, ?_⟩
    · rw [x0, x3, mem_]
      exact ⟨issue.1, issue.2.after f h3⟩
    rw [mem_]
    exact ((before.join h3).forget (l' := []) nofun).weaken total
  | malformed =>
    refine Served.block (skip h3 code user run2 (by rw [bit, issue.1]; rfl)
      (by rw [issue.1]; decide)) fun x ⟨tested, mem_⟩ => .done ⟨.inl tested, ?_⟩
    rw [mem_]
    refine (Kept.forget (l' := saved q link sig) (before.join h3) ?_).weaken total
    exact fun q mem => .tail _ (.tail _ mem)
  | ready => exact absurd rfl bad

/-- Every run from the end of the pops reaches the answer of the Script rule
for one ECDSA signature check, if every run from the new verifier for a key
that parses reaches the ECDSA verdict. The memory `mid` is the one at the return of
the constructor. -/
theorem checkSig_by (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start s.mem (popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (constructor : Linked p I start (SigParse.Construct.here w, SigParse.Construct.text w))
    (canonical : link.toNat < 2 ^ 47)
    (given : Facts p H ⟨sp, depth, layout.top⟩ s.mem q cur flags script sig key index C)
    (program : Source p H ⟨sp, depth, layout.top⟩ s.mem (q.vm + 392) 8 ∧
      (readLE s.mem (q.vm + 392) 8 ≠ 0 ↔ w = true))
    (engine : w = true → WitnessInputs p H ⟨sp, depth, layout.top⟩ s.mem q.vm ctx)
    (verify : ∀ {t : State} {mid : Memory} {taken : Nat} (filled : 0 < sig.length),
      Spend.keyParses key = true →
      Kept p H layout sp g depth I start s.mem (saved q link sig) taken mid →
      Kept p H layout sp g depth I start mid (saved q link sig) 0 t.mem →
      t.mem = Execute.verifierMoves mid sp → Runs (here + 2318) sp g t →
      readLE mid sp 1 = SigParse.Construct.tag w →
      Holds mid (sp + 8) ((SigParse.Verifier.made q cur).fields (script.drop cur.sep) sig key
        (sig.getLast (List.ne_nil_of_length_pos filled))) →
      cost ≤ H.room mid →
      Served p lib (Verdict p H sp g depth I start s.mem q link sig
        (ctx.checkEcdsa sig key (Script.ecdsaScriptCode version (script.drop cur.sep) sig)
          version) (taken + cost)) t)
    (room : parseCost H fee + (cost + (H.charge 24 + askFee)) ≤ H.room s.mem) :
    Served p lib (Answered p H sp g depth I start s.mem q link flags sig
      (checkSigAnswer flags ctx version (script.drop cur.sep) sig key)
      (parseCost H fee + (cost + (H.charge 24 + askFee)))) s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  refine Served.block (select entry h code user given program.1)
    fun t0 ⟨run0, h0, r0, r3, r1, r9⟩ => ?_
  by_cases zero : sig.length = 0
  · rw [ite_eq_left zero] at run0
    obtain rfl := List.length_eq_zero_iff.mp zero
    rw [Spend.checkSigAnswer_emptySignature]
    exact (empty_run h0 needs given run0 r9).mono fun _ ⟨done, k⟩ =>
      ⟨done, k.weaken (Nat.zero_le _)⟩
  rw [ite_eq_right zero] at run0
  have filled := Nat.pos_of_ne_zero zero
  have ne : sig ≠ [] := List.ne_nil_of_length_pos filled
  refine Served.block (clear h0 code user run0 ⟨r0, r3, r1, r9⟩)
    fun t0 ⟨run0, h0, regs⟩ => ?_
  refine Served.block (route h0 code user run0 program (fun yes => (engine yes).version) regs)
    fun t1 ⟨run1, h1, regs⟩ => ?_
  refine Served.block (begin h1 code user some' run1 regs) fun t2 ⟨m, h2, at2, args⟩ => ?_
  obtain ⟨d, deep, build⟩ := needs.build
  have k2 := h2.entered at2 some'
  have g2 := given.after k2
  have below : 352 ≤ 8 + layout.top := by decide
  have area : (StackArea.mk sp depth layout.top).callee 8 (560 + d) 352 =
      ⟨t2.regs 4, 560 + d, 352⟩ :=
    congrArg (fun b => (⟨b, 560 + d, 352⟩ : StackArea)) at2.1.stack.symm
  have lent := g2.within (k := 8) (d := 560 + d) (top := 352) k2.frame deep below
  rw [area] at lent
  have left := k2.effect.grown.room
  refine (construct_run (at2.enter h2.frame constructor deep below (by cases w <;> decide))
    constructor build le_rfl args (lent.inputs filled) lent.scriptAt given.fits (by omega)).bind
    fun u ⟨back, issue, holds, effect⟩ => ?_
  have h3 := k2.join (k2.rebase.replied at2 some' effect (of_decide_eq_true rfl) (by decide))
  have place : t2.regs 4 + 8 = sp := by
    rw [at2.1.stack]
    exact BitVec.sub_add_cancel _ _
  rw [place] at holds
  have left := h3.effect.grown.room
  refine Served.block (copy h3.rebase code user (at2.back back)
    fun yes => ((engine yes).after given.tx h3).cache)
    fun v ⟨run4, h4, mem4, v7, v6⟩ => ?_
  have since := issue.before k2.effect.grown
  have rule := derFault_answer (flags := flags) ne
  obtain ⟨method, last⟩ : ∃ method, sig.getLast? = some method :=
    ⟨_, List.getLast?_eq_some_getLast ne⟩
  by_cases ready : parsed flags sig key = .ready
  · rw [ite_eq_left (issue.ready_iff.mpr ready)] at run4
    have broken : derFault flags sig = none := by
      cases fault : derFault flags sig with
      | none => rfl
      | some failure =>
        rw [parsed, fault] at ready
        exact absurd ready nofun
    rw [checkSigAnswer, rule, ite_eq_left broken]
    obtain ⟨tagAt, fields⟩ := holds ready
    have keyed : Spend.keyParses key = true := by
      rw [Spend.parsed, broken] at ready
      by_contra no
      simp [no] at ready
    exact (verify filled keyed h3 h4 mem4 run4 tagAt fields (by omega)).mono fun w done =>
      ⟨done.1, done.2.weaken (by omega)⟩
  rw [ite_eq_right fun zero => ready (issue.ready_iff.mp zero)] at run4
  refine (failed_run h3 h4 needs canonical run4 v7 v6 h.frame since ready (by omega)).mono
    fun w done => ?_
  cases broken : derFault flags sig with
  | some failure =>
    rw [show parsed flags sig key = .encoding failure by rw [parsed, broken]] at done
    rw [checkSigAnswer, rule, broken]
    exact ⟨failure, broken, done.1, done.2.1, done.2.2.weaken (by omega)⟩
  | none =>
    have good : (Spend.keyParses key && Spend.signatureParses sig.dropLast) = false := by
      by_contra yes
      exact ready (by rw [parsed, broken]; simp [yes])
    rw [show parsed flags sig key = .malformed by rw [parsed, broken]; simp [good]] at done
    rw [checkSigAnswer, rule, ite_eq_left broken]
    change Verdict p H sp g depth I start s.mem q link sig (ctx.checkEcdsa sig key _ version) _ w
    rw [refused _ good]
    exact ⟨done.1, done.2.weaken (by omega)⟩

end BtcLean.Impl.ISA.X86.OpCheckSig

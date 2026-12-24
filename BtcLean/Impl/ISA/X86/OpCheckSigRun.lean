import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.X86.ConstructRun
import BtcLean.Impl.ISA.X86.OpCheckSigBlocks
import BtcLean.Impl.ISA.X86.OpCheckSigNeeds
import BtcLean.Impl.ISA.X86.VerifierDispatch

/-!
  # The answer of btcd's CHECKSIG opcode for any script code on x86-64

  This joins opcodeCheckSig with all its callees, from the end of the two pops
  to the point where the opcode knows its answer. The signature, the key, the
  script and the position after the last executed OP_CODESEPARATOR are
  arbitrary, and so are the transaction, the input and all addresses. The
  script is a legacy script, so this covers P2PK, P2PKH, bare scripts and P2SH.

  The instructions of the Go runtime, of the secp256k1 package, of errors.As
  and of the double hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode answers what the Script rule for one ECDSA signature check
    says: true, false or the DER error.
  * Only the stack area and free heap memory change.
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
open BtcLean.Impl.ISA.X86.SigVerify (sigVerify_run)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth fee hashFee checkFee askFee index cost : Nat} {I : Word → Prop} {start first : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext}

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

/-- What one call takes from the heap at most. -/
def checkCost (H : GoHeap) (fee hashFee checkFee askFee : Nat) (q : Args) (cur : Cursor)
    (script sig : List UInt8) (m : Memory) : Nat :=
  parseCost H fee + (BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
    (script.drop cur.sep) sig m + (H.charge 24 + askFee))

/-- The path of an empty signature. -/
private theorem empty_run
    (h : Kept p H layout sp g depth I start first
      ((352, 8, word ([] : List UInt8).length) :: popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start)
    (given : Given p H ⟨sp, depth, layout.top⟩ first q cur flags script [] key index)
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
    ctx.checkEcdsa sig key code .base = false := by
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
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start)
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

/-- From the new verifier to the verdict. The memory `mid` is the one at the
return of the constructor. -/
private theorem checked_run {mid : Memory}
    (before : Kept p H layout sp g depth I start first (saved q link sig) cost mid)
    (h : Kept p H layout sp g depth I start mid (saved q link sig) 0 s.mem)
    (mem_ : s.mem = Execute.verifierMoves mid sp)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start)
    (run : Runs (here + 2318) sp g s)
    (given : Given p H ⟨sp, depth, layout.top⟩ first q cur flags script sig key index)
    (filled : 0 < sig.length) (tag : readLE mid sp 1 = 1)
    (fields : Holds mid (sp + 8) ((SigParse.Verifier.made q cur).fields (script.drop cur.sep) sig
      key (sig.getLast (List.ne_nil_of_length_pos filled))))
    (tx : Spend.TxRead.body first (q.vm + 8) = ctx.tx.body) (at_ : index = ctx.index)
    (room : BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
      (script.drop cur.sep) sig first ≤ H.room mid) :
    Served p lib (Verdict p H sp g depth I start first q link sig
      (ctx.checkEcdsa sig key (Script.ecdsaScriptCode .base (script.drop cur.sep) sig) .base)
      (cost + BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
        (script.drop cur.sep) sig first)) s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  have h1 := before.join h
  refine Served.block (verify h1 code user some' run) fun t ⟨at1, t0⟩ => ?_
  have k1 := h1.entered at1 some'
  obtain ⟨d, deep, verifier⟩ := needs.verify
  have area : (StackArea.mk sp depth layout.top).callee 8 (192 + d) 16 =
      ⟨t.regs 4, 192 + d, 16⟩ :=
    congrArg (fun b => (⟨b, 192 + d, 16⟩ : StackArea)) at1.1.stack.symm
  have lent := (given.after k1).within (k := 8) (d := 192 + d) (top := 16) k1.frame deep
    (show 16 ≤ 8 + layout.top by decide)
  rw [area] at lent
  have still (off n : Nat) (fits : off + n ≤ layout.top) :
      readLE t.mem (sp + word off) n = readLE s.mem (sp + word off) n :=
    (at1.hidden h1.frame some').read (h1.frame.slot fits) nofun
  have record := moved tag fields
  rw [← mem_] at record
  have up (off : Nat) : sp + word 424 + 8 + word off = sp + word (432 + off) := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc sp]
    rfl
  have base : sp + word 424 + 8 = sp + word 432 := by rw [word, word]; bv_decide
  have fields' : Holds t.mem (sp + word 424 + 8) ((SigParse.Verifier.made q cur).fields
      (script.drop cur.sep) sig key (sig.getLast (List.ne_nil_of_length_pos filled))) :=
    fun f mem => by
      have value := record.2 f mem
      have bound : f.1 + f.2.1 ≤ 112 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> exact of_decide_eq_true rfl
      rw [up] at value ⊢
      exact (still _ _ ((Nat.add_assoc 432 f.1 f.2.1).trans_le
        ((Nat.add_le_add_left bound 432).trans (by decide)))).trans value
  have source : Source p H ⟨t.regs 4, 192 + d, 16⟩ t.mem (sp + word 424 + 8) 112 := by
    rw [base]
    exact k1.lot at1 deep (by decide) (show 432 + 112 ≤ layout.top by decide)
  have same : ∀ x, Reads p H ⟨sp, depth, layout.top⟩ first x → t.mem x = first x :=
    fun _ => k1.byte
  have cost : BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
      (script.drop cur.sep) sig t.mem = BaseVerify.charge H hashFee checkFee
      (SigParse.Verifier.made q cur) (script.drop cur.sep) sig first := by
    rw [BaseVerify.charge, BaseVerify.charge, Legacy.charge, Legacy.charge]
    exact congrArg (fun n => Removal.charge H _ sig + (H.charge _ + (n + (H.charge 32 + hashFee))) +
      checkFee) (Legacy.charge_kept (H := H) same given.tx).2.2
  have left := (h.entered at1 some').effect.grown.room
  refine (sigVerify_run (at1.enter h1.frame needs.dispatch deep (by decide) (by decide))
    needs.dispatch verifier le_rfl t0
    (k1.lot at1 deep (by decide) (show 424 + 1 ≤ layout.top by decide))
    ((still 424 1 (by decide)).trans record.1) (lent.verify filled source fields')
    (by rw [cost]; omega)).bind fun u ⟨back, bit, effect⟩ => ?_
  rw [cost] at effect
  have h2 := h1.called at1 some' effect (of_decide_eq_true rfl) (by decide)
  refine Served.block (settle h2 code user (at1.back back)) fun v ⟨tested, mem2⟩ =>
    .done ⟨.inl ?_, ?_⟩
  · have verdict := bit.trans (BaseVerify.verdict_checkEcdsa
      (List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos filled))
      ((given.tx.body same).trans tx) at_)
    rwa [verdict] at tested
  rw [mem2]
  exact h2.weaken (by omega)

/-- Every run from the end of the pops reaches the answer of the Script rule
for one ECDSA signature check. The script code is the script after the last
executed OP_CODESEPARATOR, and it must parse, as btcd's engine checks before it
runs a script. The memory holds the spending transaction. -/
theorem checkSig_run (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start s.mem (popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start)
    (canonical : link.toNat < 2 ^ 47)
    (given : Given p H ⟨sp, depth, layout.top⟩ s.mem q cur flags script sig key index)
    (tx : Spend.TxRead.body s.mem (q.vm + 8) = ctx.tx.body) (at_ : index = ctx.index)
    (room : checkCost H fee hashFee checkFee askFee q cur script sig s.mem ≤ H.room s.mem) :
    Served p lib (Answered p H sp g depth I start s.mem q link flags sig
      (checkSigAnswer flags ctx .base (script.drop cur.sep) sig key)
      (checkCost H fee hashFee checkFee askFee q cur script sig s.mem)) s := by
  have user := needs.user
  have some' := needs.deep
  have code := needs.code
  refine Served.block (select entry h code user given) fun t0 ⟨run0, h0, r0, r3, r1, r9⟩ => ?_
  by_cases zero : sig.length = 0
  · rw [ite_eq_left zero] at run0
    obtain rfl := List.length_eq_zero_iff.mp zero
    rw [Spend.checkSigAnswer_emptySignature]
    exact (empty_run h0 needs given run0 r9).mono fun _ ⟨done, k⟩ =>
      ⟨done, k.weaken (Nat.zero_le _)⟩
  rw [ite_eq_right zero] at run0
  have filled := Nat.pos_of_ne_zero zero
  have ne : sig ≠ [] := List.ne_nil_of_length_pos filled
  unfold checkCost at room
  refine Served.block (clear h0 code user run0 given ⟨r0, r3, r1, r9⟩)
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
  refine (construct_run (at2.enter h2.frame build.constructor deep below (by decide)) build le_rfl
    args (lent.inputs filled) lent.scriptAt given.fits (by omega)).bind
    fun u ⟨back, issue, holds, effect⟩ => ?_
  have h3 := k2.join (k2.rebase.replied at2 some' effect (of_decide_eq_true rfl) (by decide))
  have place : t2.regs 4 + 8 = sp := by
    rw [at2.1.stack]
    bv_decide
  rw [place] at holds
  have left := h3.effect.grown.room
  refine Served.block (copy h3.rebase code user (at2.back back))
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
    refine (checked_run h3 h4 mem4 needs run4 given filled tagAt fields tx at_
      (by omega)).mono fun w done => ?_
    exact ⟨done.1, done.2.weaken (by unfold checkCost; omega)⟩
  rw [ite_eq_right fun zero => ready (issue.ready_iff.mp zero)] at run4
  refine (failed_run h3 h4 needs canonical run4 v7 v6 h.frame since ready (by omega)).mono
    fun w done => ?_
  cases broken : derFault flags sig with
  | some failure =>
    rw [show parsed flags sig key = .encoding failure by rw [parsed, broken]] at done
    rw [checkSigAnswer, rule, broken]
    exact ⟨failure, broken, done.1, done.2.1, done.2.2.weaken (by unfold checkCost; omega)⟩
  | none =>
    have good : (Spend.keyParses key && Spend.signatureParses sig.dropLast) = false := by
      by_contra yes
      exact ready (by rw [parsed, broken]; simp [yes])
    rw [show parsed flags sig key = .malformed by rw [parsed, broken]; simp [good]] at done
    rw [checkSigAnswer, rule, ite_eq_left broken]
    change Verdict p H sp g depth I start s.mem q link sig (ctx.checkEcdsa sig key _ .base) _ w
    rw [refused _ good]
    exact ⟨done.1, done.2.weaken (by unfold checkCost; omega)⟩

end BtcLean.Impl.ISA.X86.OpCheckSig

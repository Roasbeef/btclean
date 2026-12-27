import BtcLean.Impl.ISA.RV64.OpCheckSigEmpty
import BtcLean.Impl.ISA.RV64.OpCheckSigFail
import BtcLean.Impl.ISA.RV64.OpCheckSigJudge
import BtcLean.Impl.ISA.RV64.OpCheckSigVerify
import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.X86.SigCacheKeys

/-!
  # The answer of the RV64 CHECKSIG opcode for any script code

  This joins btcd's opcodeCheckSig with all its callees, from the end of the
  two pops to the point where the opcode knows its answer. The signature, the
  key, the script and the position after the last executed OP_CODESEPARATOR
  are arbitrary, and so are the transaction, the input and all addresses. The
  script is a legacy script, so this covers P2PK, P2PKH, bare scripts and P2SH.

  The instructions of the Go runtime, of the secp256k1 package, of errors.As
  and of the double hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode answers what the Script rule for one ECDSA signature check
    says: true, false or the DER error.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.SigParse (parseCost)
open BtcLean.Impl.ISA.Spend (checkSigAnswer derFault derFault_answer parsed DerFailure)
open BtcLean.Impl.ISA.Spend.TxRead (count)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8}
  {m : Memory} {failure : DerFailure} {bit : Bool} {spent more : Nat} {s : State}
  {ctx : SpendContext} {version : Script.SigVersion} {cost : Nat} {K : State → Prop}

/-- The opcode either knows the verdict or has returned a script error. -/
def Answered (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (answer : Except Script.ScriptError Bool)
    (spent : Nat) (m : Memory) (t : State) : Prop :=
  match answer with
  | .ok bit => Verdict p H S V E a c flags script sig key bit spent m t
  | .error _ => ∃ failure, derFault flags sig = some failure ∧ Rejected p H a c failure spent m t

/-- A higher bound for the cost. -/
theorem Answered.raise {answer : Except Script.ScriptError Bool}
    (h : Answered p H S V E a c flags script sig key answer spent m s) (le : spent ≤ more) :
    Answered p H S V E a c flags script sig key answer more m s :=
  match answer, h with
  | .ok _, verdict =>
    ⟨verdict.site, verdict.stack, verdict.thread, verdict.paused.env, verdict.paused.slots,
      ⟨verdict.paused.step.grown.live, by have := verdict.paused.step.grown.room; omega⟩,
      verdict.paused.step.kept⟩
  | .error _, ⟨failure, broken, h⟩ => ⟨failure, broken, h.pc, h.stack, h.thread, h.outer, h.outcome,
      ⟨h.step.grown.live, by have := h.step.grown.room; omega⟩, h.step.kept⟩

/-- What one call takes from the heap at most. -/
def checkCost (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call) (code sig : List UInt8)
    (m : Memory) : Nat :=
  parseCost H V + (BaseVerify.callCost H S V (c.verify a.sp) code sig m + (H.charge 24 + E.fee))

private theorem Verdict.raise
    (h : Verdict p H S V E a c flags script sig key bit spent m s) (le : spent ≤ more) :
    Verdict p H S V E a c flags script sig key bit more m s :=
  ⟨h.site, h.stack, h.thread, h.paused.env, h.paused.slots,
    ⟨h.paused.step.grown.live, by have := h.paused.step.grown.room; omega⟩, h.paused.step.kept⟩

private theorem Rejected.raise (h : Rejected p H a c failure spent m s) (le : spent ≤ more) :
    Rejected p H a c failure more m s :=
  ⟨h.pc, h.stack, h.thread, h.outer, h.outcome,
    ⟨h.step.grown.live, by have := h.step.grown.room; omega⟩, h.step.kept⟩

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

/-- The answer of the opcode for either kind of verifier. The verifier has to
give the verdict of the Script rule when both parsers accept, for at most
`cost` bytes of the heap. The proof may assume a property `K` that every run
keeps. -/
theorem checkSig_by (entry : Entry a.sp c sig.length s)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem)
    (frame : Frame p H S V E a c script sig key)
    (steady : ∀ {post : State → Prop}, Served p lib post s →
      Served p lib (fun t => post t ∧ K t) s)
    (verify : ∀ t method, sig.getLast? = some method →
      Paused p H S V E a c flags script sig key (parseCost H V) s.mem t.mem → K t →
      t.pc = btcdRV64OpcodeCheckSigBase + 2032 → t.regs 2 = a.sp → t.regs 27 = c.thread →
      t.regs 13 = 0 →
      SigParse.Object c.witness c.vm c.slices c.cur key.length sig.length script.length method
        (a.sp + Tokenizer.word 432) t.mem →
      cost ≤ H.room t.mem → key.length ≠ 32 →
      Served p lib (Verdict p H S V E a c flags script sig key
        (ctx.checkEcdsa sig key (Script.ecdsaScriptCode version (script.drop c.cur.sep) sig)
          version) (parseCost H V + cost) s.mem) t)
    (room : parseCost H V + (cost + (H.charge 24 + E.fee)) ≤ H.room s.mem)
    (boxes : Boxes p lib H) (parses : Ecdsa.Parses p lib H V)
    (target : MakesTarget p lib H) (classifies : Classifies p lib H E) :
    Served p lib (Answered p H S V E a c flags script sig key
      (checkSigAnswer flags ctx version (script.drop c.cur.sep) sig key)
      (parseCost H V + (cost + (H.charge 24 + E.fee))) s.mem) s := by
  have paused : Paused p H S V E a c flags script sig key 0 s.mem s.mem :=
    ⟨env, slots, .stack frame.place.held fun _ _ => rfl⟩
  rcases sig.eq_nil_or_concat with rfl | ⟨init, method, form⟩
  · rw [Spend.checkSigAnswer_emptySignature]
    exact (entry.empty paused frame).mono fun _ done => done.raise (Nat.zero_le _)
  have ne : sig ≠ [] := by simp [form]
  have last : sig.getLast? = some method := by simp [form]
  refine (steady (entry.judge paused frame last (by omega) boxes parses)).bind
    fun t ⟨judged, keeps⟩ => ?_
  have grown := judged.paused.step.grown.room
  have rule := derFault_answer (flags := flags) ne
  cases broken : derFault flags sig with
  | some failure =>
    have kind : parsed flags sig key = .encoding failure := by rw [parsed, broken]
    rw [kind] at judged
    refine (judged.classify frame env.used (by simp) (by omega) target
      classifies).bind fun u classified => ?_
    refine (classified.reject frame).mono fun v done => ?_
    rw [checkSigAnswer, rule, broken]
    exact ⟨failure, broken, done.raise (by omega)⟩
  | none =>
    have answer : checkSigAnswer flags ctx version (script.drop c.cur.sep) sig key =
        .ok (ctx.checkEcdsa sig key
          (Script.ecdsaScriptCode version (script.drop c.cur.sep) sig) version) := by
      rw [checkSigAnswer, rule, ite_eq_left broken]
      rfl
    rw [answer]
    cases good : Spend.keyParses key && Spend.signatureParses sig.dropLast with
    | false =>
      have kind : parsed flags sig key = .malformed := by
        rw [parsed, broken]
        simp [good]
      rw [kind] at judged
      rw [refused _ good]
      refine (judged.classify frame env.used (by simp) (by omega) target
        classifies).bind fun u classified => ?_
      exact (classified.skip frame).mono fun v done => done.raise (by omega)
    | true =>
      have kind : parsed flags sig key = .ready := by
        rw [parsed, broken]
        simp [good]
      obtain ⟨pc, object⟩ := judged.ready kind
      have issue := judged.issue
      rw [kind] at issue
      exact (verify t method last judged.paused keeps pc judged.stack judged.thread issue.1 object
        (by omega) (Spend.keyParses_length (by simp_all))).mono fun u done => done.raise (by omega)

/-- Every run from the end of the pops reaches the answer of the Script rule
for one ECDSA signature check. The script code is the script after the last
executed OP_CODESEPARATOR, and it must parse, as btcd's engine checks before it
runs a script. The memory holds the spending transaction. -/
theorem checkSig_run (plain : c.witness = false) (entry : Entry a.sp c sig.length s)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem)
    (frame : Frame p H S V E a c script sig key) (code : Spend.Parses (script.drop c.cur.sep))
    (tx : Spend.TxRead.body s.mem (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : checkCost H S V E a c (script.drop c.cur.sep) sig s.mem ≤ H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S)
    (checks : SigCache.Checks p lib H V) (parses : Ecdsa.Parses p lib H V)
    (boxes : Boxes p lib H) (target : MakesTarget p lib H) (classifies : Classifies p lib H E) :
    Served p lib (Answered p H S V E a c flags script sig key
      (checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key)
      (checkCost H S V E a c (script.drop c.cur.sep) sig s.mem) s.mem) s := by
  refine checkSig_by (K := fun _ => True) entry env slots frame
    (fun run => run.mono fun _ done => ⟨done, trivial⟩)
    (fun t method last paused _ pc stack thread nil object left parsed => ?_) room boxes parses
    target classifies
  obtain ⟨body, ins, cost⟩ := env.tx_after
    (size := (Script.findAndDelete (script.drop c.cur.sep) (Script.pushEncoding sig)).length)
    paused.step
  have cost : BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig t.mem =
      BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig s.mem :=
    congrArg (Removal.callCost H (script.drop c.cur.sep) sig + · + V.fee) cost
  rw [plain] at object
  refine (paused.verify frame pc stack thread nil object parsed code (by rw [ins]; exact valid)
    (by rw [cost]; exact left) moves alloc make copies hashes
    checks).mono fun u ⟨upc, usp, ug, ulen, uvm, bit, last'⟩ => ?_
  have body : Spend.TxRead.body t.mem ((c.verify a.sp).vm + 8) = ctx.tx.body := body.trans tx
  have index : (c.verify a.sp).index = ctx.index := index
  have verdict := bit.trans (BaseVerify.verdict_checkEcdsa (key := key) last body index)
  exact Verdict.raise ⟨.inl ⟨upc, verdict, ulen, uvm⟩, usp, ug, last'⟩ (by rw [cost])

end BtcLean.Impl.ISA.RV64.OpCheckSig

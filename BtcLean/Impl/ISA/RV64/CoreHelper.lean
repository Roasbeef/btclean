import BtcLean.Impl.ISA.RV64.CoreHelperLeave
import BtcLean.Impl.ISA.RV64.CoreHelperRequest
import BtcLean.Impl.ISA.RV64.CoreHelperRules
import BtcLean.Impl.ISA.RV64.CoreHelperStart
import BtcLean.Impl.ISA.Spend.CheckSigBy

/-!
  # RV64 EvalChecksig for any script code

  The helper is entered by the interpreter with a script code of any
  contents. It returns the reference answer to CHECKSIG through its return
  value, its result byte and the status word.

  Checked claims:
  * The three values satisfy the shared CHECKSIG rule.
  * The caller's registers, memory and blocks survive, and all storage is
    given back.
  * The virtual checker call is a stated condition. It receives the
    reference script code.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {E : HelperCall}
  {ptrSig ptrKey start table target : Word} {k need : Nat} {u : State} {post : State → Prop}
  {sig key code : List UInt8}

/-- What the interpreter observes after the return. -/
def Answered (H : Heap (Data p)) (E : HelperCall) (k : Nat) (before : Memory)
    (answer : Except Script.ScriptError Bool) (v : State) : Prop :=
  CallSite (E.sp + 240#64) E.g E.back v ∧
  H.Keeps [helperRange E.sp, (E.err, 4), (E.out, 1)] before v.mem ∧ H.room v.mem k ∧
  ∃ returned result : Bool,
    v.regs 10 = (if returned then 1 else 0) ∧
    (returned = true → v.mem E.out = if result then (1 : BitVec 8) else 0) ∧
    Spend.CheckSigReturned answer returned result ((readLE before E.err 4).truncate 32)
      ((readLE v.mem E.err 4).truncate 32)

/-- EvalChecksig returns the reference answer for every script code. The
blocks of its callers stay live. -/
theorem evalChecksig {ctx : CheckContext}
    (ses : Session p H lib (helperRange E.sp) u.mem E.cell)
    (r : HelperRequest p H u (k + need + 20) E ptrSig ptrKey start table target sig key code)
    (check : CheckerCall p H lib post (helperRange E.sp) u.mem k need E.sp (helperEntry + 530)
      (E.sp + 56#64) E.sig E.key E.checker target E.version
      (Script.ecdsaScriptCode E.version code sig)
      (ctx.checkEcdsa sig key (Script.ecdsaScriptCode E.version code sig) E.version))
    (next : ∀ v, Answered H E k u.mem
      (Spend.checkSigAnswerBy E.flags ctx E.version code sig key) v →
      (∀ b n, 0 < n → H.block u.mem b n → H.block v.mem b n) →
      (∀ x, H.taken u.mem x → H.taken v.mem x) → Served p lib post v) :
    Served p lib post u := by
  have frame : StackFrame (helperRange E.sp) 65536 240 E.sp := ⟨r.aligned, .refl⟩
  have small : code.length ≤ heapLimit := by
    have := r.limit
    unfold slack at this
    omega
  have short : (Script.ecdsaScriptCode E.version code sig).length < 2 ^ 30 := by
    refine lt_of_le_of_lt (b := code.length) ?_ (lt_of_le_of_lt small (by decide))
    unfold Script.ecdsaScriptCode
    split
    · exact Script.findAndDelete_length_le ..
    · exact le_rfl
  have work0 : HeapWork H (helperRange E.sp) u.mem u.mem [] (k + need + 20) :=
    .start r.stack r.requests
  refine startHelper ses frame work0 r.pc r.top r.kept r.link r.sigArg r.keyArg r.first r.last
    r.flagsArg r.checkerArg r.versionArg r.errArg r.errRead r.outArg r.outRead small r.codeRead
    r.codeOwn r.codeAway r.codeData fun s2 data cap pc2 hold2 h2 => ?_
  refine scriptCode ses frame h2 pc2 hold2 r.sigVec r.sigSmall r.limit
    fun s3 d c pc3 hold3 h3 => ?_
  refine encodingRules ses frame h3 pc3 hold3 r.sigVec r.sigSmall r.errSome r.errWrite r.errOwn
    r.errAway r.errGuard r.errSlot (fun good s4 pc4 hold4 pass4 h4 => ?_)
    (fun bad s4 pc4 hold4 fail h4 => ?_)
  · have object := (h4.work.read r.methodOwn r.methodAway.reads).trans r.method
    have entry := (h4.work.read r.entryOwn r.entryAway.reads).trans r.entry
    obtain ⟨pc0, r4, m4⟩ := s4
    dsimp only at *
    subst pc4
    obtain ⟨s5, path5, q, call5, hold5, one5, a0, a1, a2, a3, a4⟩ := askChecker
      (ses.code h4.work) hold4 pass4 object entry r.methodRead r.entryRead r.targetEven
    have mem5 := call5.mem
    rw [← mem5] at h4
    have work5 := h4.work
    rw [List.append_nil] at work5
    refine .code path5 (check s5 m4 d c q call5 a0 a1 a2 a3 a4 work5 h4.script
      fun s6 site6 bit6 keep6 work6 => ?_)
    have low : E.sp - 65536#64 + BitVec.ofNat 64 65536 = E.sp := BitVec.sub_add_cancel _ _
    have h6 : HelperMemory H (helperRange E.sp) u.mem [] k E d c
        (Script.ecdsaScriptCode E.version code sig) s6.mem :=
      h4.after frame keep6 (fun q mem => List.mem_singleton.mp mem ▸ h4.below frame low (by decide))
        (by rwa [List.append_nil])
    have hold6 := hold5.back site6
    have spare := (site6.kept 24 (by simp [CoreSha.saved])).trans one5
    have linked6 := ses.code h6.work
    obtain ⟨pc6, r6, m6⟩ := s6
    obtain ⟨rfl, -, -⟩ := site6
    dsimp only at *
    obtain ⟨s7, path7, pc7, hold7, bit7, mem7⟩ := takeAnswer linked6 hold6 spare r.outWrite bit6
    have h7 := h6.poke (x := r6 10) frame r.outOwn r.outAway r.outGuard
    rw [← mem7] at h7
    have ses7 := ses.poke (x := r6 10) r.outOwn r.outWrite.2 r.outSlot
    refine .code path7 (leaveHelper ses7 frame h7 pc7 hold7 r.even short
      fun v site bit work => next v ⟨site, ?_, work.room, true,
        ctx.checkEcdsa sig key (Script.ecdsaScriptCode E.version code sig) E.version, ?_,
        fun _ => ?_, ?_⟩ (fun b n pos old =>
          work.older b n pos ((Heap.same_store r.outOwn).2.1 ▸ old)) fun x own =>
            work.old ((Heap.same_store r.outOwn).1 ▸ own))
    · refine (work.unpoke r.outOwn).parts ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, by simp, .refl⟩, ⟨(E.out, 1), by simp, .refl⟩⟩
    · exact bit.trans bit7
    · have byte := work.read (a := E.out) (n := 1)
        (fun i lt => (Heap.same_store r.outOwn).1 ▸ r.outOwn i lt) r.outAway.reads
      rw [X86.StackReads.one, readByte] at byte
      have := congrArg (BitVec.truncate 8) byte
      rw [bit6] at this
      revert this
      cases ctx.checkEcdsa sig key (Script.ecdsaScriptCode E.version code sig) E.version <;>
        intro this <;> simpa using this
    · have status : readLE v.mem E.err 4 = readLE u.mem E.err 4 :=
        (work.read (fun i lt => (Heap.same_store r.outOwn).1 ▸ r.errOwn i lt) r.errAway.reads).trans
          (storeLE_changes.read (.single r.outErr.reads))
      rw [status, Spend.checkSigAnswerBy, good]
      exact ⟨rfl, fun ok eq => ⟨by simpa [Except.map] using eq, rfl⟩,
        fun _ eq => by simp [Except.map] at eq⟩
  · have ses4 := ses.poke (x := 23) r.errOwn r.errWrite.2 r.errSlot
    refine leaveHelper ses4 frame h4 pc4 hold4 r.even short
      fun v site bit work => next v ⟨site, ?_, ?_, false, false, bit.trans fail, by simp, ?_⟩
        (fun b n pos old => work.older b n pos ((Heap.same_store r.errOwn).2.1 ▸ old)) fun x own =>
          work.old ((Heap.same_store r.errOwn).1 ▸ own)
    · refine (work.unpoke r.errOwn).parts ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, by simp, .refl⟩, ⟨(E.err, 4), by simp, .refl⟩⟩
    · exact (work.fewer (n := need)).room
    · have status : (readLE v.mem E.err 4).truncate 32 = (23 : BitVec 32) := by
        rw [work.read (fun i lt => (Heap.same_store r.errOwn).1 ▸ r.errOwn i lt) r.errAway.reads,
          X86.StackReads.four]
        rfl
      rw [status, Spend.checkSigAnswerBy, bad]
      exact ⟨rfl, fun ok eq => by simp [Except.map] at eq, fun _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend

import BtcLean.Impl.ISA.Spend.CheckSigBy
import BtcLean.Impl.ISA.X86.CheckSigAsk
import BtcLean.Impl.ISA.X86.CheckSigCopy
import BtcLean.Impl.ISA.X86.CheckSigEnter
import BtcLean.Impl.ISA.X86.CheckSigLeave
import BtcLean.Impl.ISA.X86.CheckSigRequest
import BtcLean.Impl.ISA.X86.CheckSigRules

/-!
  # x86-64 EvalChecksig for any script code

  The helper is entered by the interpreter with a script code of any
  contents. It returns the reference answer to CHECKSIG through its return
  value, its result byte and the status word.

  Checked claims:
  * The three values satisfy the shared CHECKSIG rule.
  * The caller's registers, memory and blocks survive, and all storage is
    given back.
  * A failed call returns zero in all 32 bits of EAX.
  * The virtual checker call is a stated condition. It receives the
    reference script code.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {base m : Memory}
  {fs sp vecSig ptrSig vecKey ptrKey start checker table target err out : Word}
  {k need : Nat} {u : State} {post : State → Prop} {g : Nat → Word}
  {flags : Script.Flags} {version : SigVersion} {sig key code : List UInt8}

/-- The condition on the virtual checker call. The callee answers `ok` for
the script object at `sp + 48`. It may use the stack below `sp` and `need`
storage requests. -/
def CheckerCall (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (base : Memory) (k need : Nat) (fs sp vecSig vecKey checker target : Word)
    (version : SigVersion) (code : List UInt8) (ok : Bool) : Prop :=
  ∀ u m data cap (q : Nat → Word), Calling sp fs q m target (here + 716) u →
    u.directionFlag = false → u.regs 7 = checker → u.regs 6 = vecSig → u.regs 2 = vecKey →
    u.regs 1 = sp + 48#64 → u.regs 8 = versionWord version →
    HeapWork H (stackRange sp) base u.mem (scriptBlocks data cap) (k + need) →
    HeapScript u.mem (sp + 48#64) data cap code →
    (∀ v, CallSite sp fs q (here + 716) v →
      (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
      H.Keeps [(sp - 65536#64, 65536)] u.mem v.mem →
      HeapWork H (stackRange sp) base v.mem (scriptBlocks data cap) k → Served p lib post v) →
    Served p lib post u

/-- What the interpreter observes after the return. -/
def Answered (H : Heap (Data p)) (sp fs err out back : Word) (g : Nat → Word) (k : Nat)
    (before : Memory) (answer : Except Script.ScriptError Bool) (v : State) : Prop :=
  CallSite (sp + 192#64) fs g back v ∧
  H.Keeps [stackRange sp, (err, 4), (out, 1)] before v.mem ∧ H.room v.mem k ∧
  ∃ returned result : Bool,
    (v.regs 0).truncate 8 = (if returned then (1 : BitVec 8) else 0) ∧
    (returned = false → (v.regs 0).truncate 32 = 0) ∧
    (returned = true → v.mem out = if result then (1 : BitVec 8) else 0) ∧
    Spend.CheckSigReturned answer returned result ((readLE before err 4).truncate 32)
      ((readLE v.mem err 4).truncate 32)

/-- The saved slots after the prologue. -/
theorem entered_saved (m : Memory) (sp fs : Word) (r : Nat → Word) :
    readLE (entered m sp fs r) sp 8 = readLE m (sp + 192#64) 8 ∧
    Slots (entered m sp fs r) sp (bodySaved r (readLE m (fs + 40#64) 8)) := by
  simp only [Slots, bodySaved, List.forall_mem_cons, entered, BitVec.ofNat_eq_ofNat]
  x86_norm [true_and]
  exact fun _ mem => absurd mem List.not_mem_nil

/-- EvalChecksig returns the reference answer for every script code. The
blocks of its callers stay live. -/
theorem evalChecksigLive {ctx : CheckContext} (cover : lib.Covers (heapLibrary H))
    (r : Request p H u (k + need + 20) sp vecSig ptrSig vecKey ptrKey start checker table target
      err out flags version sig key code)
    (check : CheckerCall p H lib post u.mem k need u.fsBase sp vecSig vecKey checker target version
      (Script.ecdsaScriptCode version code sig)
      (ctx.checkEcdsa sig key (Script.ecdsaScriptCode version code sig) version))
    (next : ∀ v, Answered H sp u.fsBase err out (readLE u.mem (sp + 184#64) 8) u.regs k u.mem
      (Spend.checkSigAnswerBy flags ctx version code sig key) v →
      (∀ b n, 0 < n → H.block u.mem b n → H.block v.mem b n) →
      (∀ x, H.taken u.mem x → H.taken v.mem x) → Served p lib post v) :
    Served p lib post u := by
  have frame : StackFrame (stackRange sp) 65536 184 sp := ⟨r.room.aligned, .refl⟩
  have ses : Session p H lib (stackRange sp) u.mem u.fsBase :=
    ⟨cover, r.linked, span_part (S := (_, 65760)) r.room.read (Part.head (by decide))
      (by norm_num [stackRange]), r.room.write, r.tls, r.guard,
      r.guardAway⟩
  have linkClear : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (sp + 184#64) 8 := by
    have := Apart.behind (a := sp - 65536#64) (n := 8) (k := 65720) 65720#64 (by decide) (by decide)
    rw [show sp - 65536#64 + 65720#64 = sp + 184#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at this
    exact this.symm.reads
  have small : code.length ≤ heapLimit := by
    have := r.limit
    unfold slack at this
    omega
  have shape : versionWord version = 0 ∨ versionWord version = 1 := by
    unfold versionWord
    split <;> simp
  obtain ⟨-, s1, path1, pc1, tls1, mem1, top1, a2, a1, live1⟩ :=
    enter (r := u.regs) (f := u.flags) r.linked r.room r.top r.tls r.guardAway.reads r.versionArg
      shape r.errArg r.outArg
  have start1 : (⟨here + 0, u.regs, u.flags, u.mem, u.fsBase⟩ : State) = u := by
    have pc : here + 0 = u.pc := (BitVec.add_zero here).trans r.pc.symm
    rw [pc]
  have path1 : CheckedTrace p u s1 := start1 ▸ path1
  have df1 : s1.directionFlag = false := path1.direction.trans r.direction
  have work0 : HeapWork H (stackRange sp) u.mem u.mem [] (k + need + 20) :=
    .start r.stack r.requests
  have work1 : HeapWork H (stackRange sp) u.mem s1.mem [] (k + need + 20) := by
    rw [mem1]
    exact work0.changes (entered_changes _ _ _ _) (by simpa using Part.refl)
  obtain ⟨check1, saved1⟩ := entered_saved u.mem sp u.fsBase u.regs
  rw [← mem1] at check1 saved1
  have codeSpan : (word code.length).toNat = code.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt small (by decide)
  refine .code path1 (copyCode cover (ses.code work1) r.room .refl work1
    ⟨pc1, top1, live1, tls1, df1⟩ (a2.trans r.first) (a1.trans r.last) small r.codeRead
    (fun i lt => work1.old (r.codeOwn i lt)) r.codeAway
    ((work1.argument (codeSpan.symm ▸ r.codeOwn) (codeSpan.symm ▸ r.codeAway.reads)).trans
      r.codeData) fun s2 data cap site2 copied => ?_)
  have own (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184) :
      H.Owned s1.mem (sp + o) n :=
    work1.owned (r := (sp + o, n)) ⟨_, by simp, frame.slot o n fit⟩
  have zero : sp + (0 : Word) = sp := BitVec.add_zero sp
  have h2 : HelperMemory H (stackRange sp) u.mem [] (k + need + 19) u.regs sp u.fsBase checker data
      cap code s2.mem := by
    refine ⟨copied.work, copied.script, ?_, saved1.keeps (lo := 120) (n := 64) copied.keeps
      (own _ _ (by decide)) (StackBlock.clearSpot sp 120 64 (by decide)) (by simp [bodySaved])⟩
    have := copied.keeps.read (own 0 8 (by decide)) (StackBlock.clearSpot sp 0 8 (by decide))
    rw [zero] at this
    exact (this.trans check1).trans r.checkerArg
  refine scriptCode ses frame r.room h2 site2 (by exact r.flagsArg) (version := version)
    (by exact rfl) (by exact r.sigArg) r.sigVec r.sigSmall r.limit fun s3 d c site3 h3 => ?_
  refine encodingRules ses frame r.room h3 site3 (by exact r.flagsArg) (by exact r.sigArg)
    (by exact rfl) r.sigVec r.sigSmall r.errSome r.errWrite r.errOwn r.errAway r.errGuard
    (fun good s4 site4 h4 spill => ?_) (fun bad s4 site4 fail h4 => ?_)
  · have linked4 := ses.code h4.work
    have object := (h4.work.read r.methodOwn r.methodAway.reads).trans r.method
    have entry := (h4.work.read r.entryOwn r.entryAway.reads).trans r.entry
    obtain ⟨pc4, r4, f4, m4, fs4⟩ := s4
    obtain ⟨rfl, top4, kept4, tls4, df4⟩ := site4
    dsimp only at *
    subst tls4
    obtain ⟨-, s5, path5, call5, a7, a6, a2, a1, a8⟩ := askChecker (f := f4) linked4 r.room top4
      h4.checker object entry r.methodRead r.entryRead r.targetUser
    have df5 := path5.direction.trans df4
    have link5 := call5.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    have h5 := h4.stores frame link5 (by decide) (by decide) (by decide) (by decide)
    have spill5 : s5.mem (sp + 8#64) = 1 := by
      have := link5.read (StackBlock.clearSpot sp 8#64 1 (by decide))
      rw [readByte, readByte, spill] at this
      simpa using congrArg (BitVec.truncate 8) this
    have version5 : ((r4 3).truncate 32).zeroExtend 64 = versionWord version := by
      rw [show r4 3 = versionWord version from kept4 3 (by simp [calleeSaved])]
      rcases shape with one | one <;> rw [one] <;> rfl
    have work5 := h5.work
    rw [List.append_nil] at work5
    refine .code path5 (check s5 m4 d c r4 call5 df5 a7
      (a6.trans ((kept4 5 (by simp [calleeSaved])).trans r.sigArg))
      (a2.trans ((kept4 12 (by simp [calleeSaved])).trans r.keyArg)) a1 (a8.trans version5)
      work5 h5.script fun s6 site6 bit6 keep6 work6 => ?_)
    have low : sp - 65536#64 + BitVec.ofNat 64 65536 = sp := BitVec.sub_add_cancel _ _
    have h6 : HelperMemory H (stackRange sp) u.mem [] k u.regs sp u.fsBase checker d c
        (Script.ecdsaScriptCode version code sig) s6.mem :=
      h5.after frame keep6 (fun q mem => List.mem_singleton.mp mem ▸ h5.below frame low (by decide))
        (by rwa [List.append_nil])
    have spill6 : s6.mem (sp + 8#64) = 1 := by
      have own : H.Owned s5.mem (sp + 8#64) 1 :=
        h5.work.owned (r := (sp + 8#64, 1)) ⟨_, by simp, frame.slot 8 1 (by decide)⟩
      have := keep6.read own (.single (apart_under (o := 8#64) (n := 1) low (by decide)
        (by decide)).reads)
      rw [readByte, readByte, spill5] at this
      simpa using congrArg (BitVec.truncate 8) this
    have linked6 := ses.code h6.work
    obtain ⟨pc6, r6, f6, m6, fs6⟩ := s6
    obtain ⟨rfl, top6, kept6, tls6, df6⟩ := site6
    dsimp only at *
    subst tls6
    obtain ⟨-, s7, path7, pc7, tls7, top7, mem7, bit7⟩ := takeAnswer (f := f6) (flags := flags)
      (out := out) linked6 r.room top6
      (((kept6 13 (by simp [calleeSaved])).trans (kept4 13 (by simp [calleeSaved]))).trans
        r.flagsArg)
      ((kept6 15 (by simp [calleeSaved])).trans (kept4 15 (by simp [calleeSaved]))) r.outWrite
      (r.outAway.symm.mono_right (frame.slot 8 1 (by decide))).reads spill6 bit6
    have h7 := h6.poke (x := r6 0) frame r.outOwn r.outAway r.outGuard
    rw [← mem7] at h7
    have ses7 := ses.poke (x := r6 0) r.outOwn r.outWrite
    have link7 : readLE (storeLE 1 u.mem out (r6 0)) (sp + 184#64) 8 =
        readLE u.mem (sp + 184#64) 8 := storeLE_changes.read (.single r.outLink.reads)
    have own7 : H.Owned (storeLE 1 u.mem out (r6 0)) (sp + 184#64) 8 := fun i lt =>
      (Heap.same_store r.outOwn).1 ▸ r.link i lt
    refine .code path7 (leaveHelper ses7 frame r.room h7
      ⟨pc7, top7, fun _ _ => rfl, tls7, path7.direction.trans df6⟩ own7 linkClear link7 r.user
      fun v site bit work => next v ⟨site, ?_, work.room, true,
        ctx.checkEcdsa sig key (Script.ecdsaScriptCode version code sig) version, ?_, by simp,
        fun _ => ?_, ?_⟩ (fun b n pos old =>
          work.older b n pos ((Heap.same_store r.outOwn).2.1 ▸ old)) fun x own =>
            work.old ((Heap.same_store r.outOwn).1 ▸ own))
    · refine (work.unpoke r.outOwn).parts ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, by simp, .refl⟩, ⟨(out, 1), by simp, .refl⟩⟩
    · exact bit.1.trans bit7
    · have byte := work.read (a := out) (n := 1)
        (fun i lt => (Heap.same_store r.outOwn).1 ▸ r.outOwn i lt) r.outAway.reads
      rw [StackReads.one, readByte] at byte
      have := congrArg (BitVec.truncate 8) byte
      rw [bit6] at this
      simpa using this
    · have status : readLE v.mem err 4 = readLE u.mem err 4 :=
        (work.read (fun i lt => (Heap.same_store r.outOwn).1 ▸ r.errOwn i lt) r.errAway.reads).trans
          (storeLE_changes.read (.single r.outErr.reads))
      rw [status, Spend.checkSigAnswerBy, good]
      exact ⟨rfl, fun ok eq => ⟨by simpa [Except.map] using eq, rfl⟩,
        fun _ eq => by simp [Except.map] at eq⟩
  · have ses4 := ses.poke (x := 23) r.errOwn r.errWrite
    have link4 : readLE (storeLE 4 u.mem err 23) (sp + 184#64) 8 = readLE u.mem (sp + 184#64) 8 :=
      storeLE_changes.read (.single r.errLink.reads)
    have own4 : H.Owned (storeLE 4 u.mem err 23) (sp + 184#64) 8 := fun i lt =>
      (Heap.same_store r.errOwn).1 ▸ r.link i lt
    refine leaveHelper ses4 frame r.room h4 site4 own4 linkClear link4 r.user
      fun v site bit work => next v ⟨site, ?_, ?_, false, false, ?_, fun _ => ?_, by simp, ?_⟩
        (fun b n pos old => work.older b n pos ((Heap.same_store r.errOwn).2.1 ▸ old)) fun x own =>
          work.old ((Heap.same_store r.errOwn).1 ▸ own)
    · refine (work.unpoke r.errOwn).parts ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, by simp, .refl⟩, ⟨(err, 4), by simp, .refl⟩⟩
    · exact (work.fewer (n := need)).room
    · rw [bit.1, fail]
      rfl
    · rw [bit.2 fail]
      rfl
    · have status : (readLE v.mem err 4).truncate 32 = (23 : BitVec 32) := by
        rw [work.read (fun i lt => (Heap.same_store r.errOwn).1 ▸ r.errOwn i lt) r.errAway.reads,
          StackReads.four]
        rfl
      rw [status, Spend.checkSigAnswerBy, bad]
      exact ⟨rfl, fun ok eq => by simp [Except.map] at eq, fun _ _ => rfl⟩

/-- EvalChecksig returns the reference answer for every script code. -/
theorem evalChecksig {ctx : CheckContext} (cover : lib.Covers (heapLibrary H))
    (r : Request p H u (k + need + 20) sp vecSig ptrSig vecKey ptrKey start checker table target
      err out flags version sig key code)
    (check : CheckerCall p H lib post u.mem k need u.fsBase sp vecSig vecKey checker target version
      (Script.ecdsaScriptCode version code sig)
      (ctx.checkEcdsa sig key (Script.ecdsaScriptCode version code sig) version))
    (next : ∀ v, Answered H sp u.fsBase err out (readLE u.mem (sp + 184#64) 8) u.regs k u.mem
      (Spend.checkSigAnswerBy flags ctx version code sig key) v → Served p lib post v) :
    Served p lib post u :=
  evalChecksigLive cover r check fun v answered _ _ => next v answered

end BtcLean.Impl.ISA.X86.CheckSig

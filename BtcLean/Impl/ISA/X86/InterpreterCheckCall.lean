import BtcLean.Impl.ISA.X86.CheckSigLinkedHelper
import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterCheckCode
import BtcLean.Impl.ISA.X86.InterpreterFailing
import BtcLean.Impl.ISA.X86.InterpreterSpend
import BtcLean.Impl.ISA.X86.InterpreterTokenRead

/-!
  # The signature check inside EvalScript on x86-64

  CHECKSIG calls EvalChecksig with both operands and the script after the
  last OP_CODESEPARATOR. The proof of EvalChecksig is reused for the lower part of the shared stack.

  Checked claims:
  * `Stage.check`: the call returns the reference answer and keeps the
    state of the interpreter.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {g : Nat → Word}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The stack pointer in the body of EvalChecksig. -/
def helperSp (E : EvalCall) : Word := E.sp - 224#64

/-- The stack of the helper below the frame. -/
theorem helperRange : stackRange (helperSp E) = (E.sp + 18446744073709485856#64, 65720) := by
  refine Prod.ext ?_ rfl
  change E.sp - 224#64 - 65536#64 = E.sp + 18446744073709485856#64
  bv_omega

/-- It is part of the interpreter's stack. -/
theorem helperPart : Part (stackRange (helperSp E)) E.range := by
  rw [helperRange]
  exact E.slot _ _ (by decide)

/-- An element is a valid operand. -/
theorem Stage.operand (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) {i : Nat}
    (lt : i < rows.length) {T : Word × Nat} (part : Part T S) :
    CheckSig.Operand p H T m (out + word (24 * i)) rows[i].ptr rows[i].bytes := by
  have fits := h.stack.fits
  obtain ⟨b, mem, inside⟩ := h.stack.header (i := i) (by omega)
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  have headerPart : Part (out + word (24 * i), 16) b := (Part.head (by decide)).trans inside
  have header := h.stack.rows i lt
  have span := h.span fixed (List.getElem_mem lt)
  have short := h.short _ (List.getElem_mem lt)
  refine ⟨by simpa using (h.header fixed lt).field 0 16 (by decide),
    h.work.owned (r := (out + word (24 * i), 16)) ⟨b, List.mem_cons_of_mem _ own, headerPart⟩,
    (((h.work.away b own).mono headerPart).symm).mono part, header.first, header.last, span.1, ?_,
    span.2.mono part, header.data, by omega⟩
  by_cases none : rows[i].bytes = []
  · rw [none]
    exact fun i lt => absurd lt (Nat.not_lt_zero i)
  · obtain ⟨b, own', part'⟩ := header.inside none
    exact h.work.owned (r := (rows[i].ptr, rows[i].bytes.length)) ⟨b, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (row_block (List.getElem_mem lt) own')))), part'⟩

/-- The arguments meet the conditions of EvalChecksig. -/
private theorem checkRequest (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (call : Calling (E.sp - 32#64) fs g heap coreAMD64EvalCheckSigBase (evalEntry + 13704) u)
    (df : u.directionFlag = false) (r7 : u.regs 7 = nextPlace out rows)
    (r6 : u.regs 6 = nextPlace out rows + 24#64) (r2 : u.regs 2 = E.codeStart)
    (r1 : u.regs 1 = E.stop) (r9 : u.regs 9 = (E.flags.truncate 32).zeroExtend 64)
    (checker : readLE u.mem (E.sp - 32#64) 8 = E.checker)
    (versionAt : readLE u.mem (E.sp - 24#64) 4 = (E.version.truncate 32).zeroExtend 64)
    (errAt : readLE u.mem (E.sp - 16#64) 8 = E.err)
    (outAt : readLE u.mem (E.sp - 8#64) 8 = E.sp + 178#64) :
    Request p H u k (helperSp E) (nextPlace out rows) second.ptr (nextPlace out rows + 24#64)
      row.ptr E.codeStart E.checker table coreAMD64CheckECDSASignatureBase E.err (E.sp + 178#64)
      flags version second.bytes row.bytes E.scriptCode := by
  have part : Part (stackRange (helperSp E)) S := helperPart.trans fixed.frame.inside
  have room' := fixed.frame.room fixed.ses (by decide)
  have low : helperSp E - BitVec.ofNat 64 65536 = E.sp + 18446744073709485856#64 :=
    congrArg Prod.fst (helperRange (E := E))
  have at184 : helperSp E + 184#64 = E.sp - 32#64 - 8 := by unfold helperSp; bv_omega
  have at192 : helperSp E + 192#64 = E.sp - 32#64 := by unfold helperSp; bv_omega
  have at200 : helperSp E + 200#64 = E.sp - 24#64 := by unfold helperSp; bv_omega
  have at208 : helperSp E + 208#64 = E.sp - 16#64 := by unfold helperSp; bv_omega
  have at216 : helperSp E + 216#64 = E.sp - 8#64 := by unfold helperSp; bv_omega
  have linkSlot : helperSp E + 184#64 = E.sp + 18446744073709551576#64 := by
    unfold helperSp; bv_omega
  have slotOwn (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) :
      H.Owned u.mem (E.sp + o) i :=
    h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, fixed.frame.slot o i fit⟩
  have link := call.link
  rw [call.top] at link
  obtain ⟨ownCode, codeAt⟩ := h.scriptData fixed
  have fits := fixed.short spend.notTap
  have len : E.scriptCode.length = E.code.length - E.separator := List.length_drop
  have codePart : Part (E.codeStart, E.scriptCode.length) (E.data, E.code.length) := by
    refine Part.at_ (s := (E.data, E.code.length)) (word E.separator) _ ?_
    rw [Counts.value (by omega), len, Nat.add_sub_cancel' within]
  have object := spend.spend.object
  have op1 := h.operand fixed (i := rows.length) (by simp) part
  have op2 := h.operand fixed (i := rows.length + 1) (by simp) part
  simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_cons_zero] at op1
  have up : out + word (24 * (rows.length + 1)) = nextPlace out rows + 24#64 := by
    rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24).symm
  have pick : (rows ++ [second] ++ [row])[rows.length + 1]'(by simp) = row := by simp
  rw [up, pick] at op2
  exact {
    pc := call.pc
    top := call.top.trans at184.symm
    direction := df
    user := by rw [at184, link]; decide
    linked := fixed.ses.code h.work
    room := by
      refine ⟨?_, ?_, ?_⟩
      · have := fixed.frame.aligned
        unfold helperSp
        rw [BitVec.toNat_sub]
        change (2 ^ 64 - 224 + E.sp.toNat) % 2 ^ 64 % 16 = 0
        omega
      · rw [low]
        exact room'.load _ _ (by decide)
      · rw [low]
        exact room'.store _ _ (by decide)
    stack := by
      rw [helperRange]
      exact slotOwn 18446744073709485856#64 65720 (by decide)
    requests := h.work.room
    link := by
      rw [linkSlot]
      exact slotOwn _ _ (by decide)
    tls := by rw [call.tls]; exact fixed.ses.tls
    guard := by rw [call.tls]; exact fun i lt => h.work.old (fixed.ses.guard i lt)
    guardAway := by rw [call.tls]; exact fixed.ses.away.mono part
    sigVec := op1
    sigArg := r7
    sigSmall := h.short _ (by simp)
    keyVec := op2
    keyArg := r6
    first := r2
    last := by
      rw [r1, len, EvalCall.stop, EvalCall.codeStart, BitVec.add_assoc, Counts.add,
        Nat.add_sub_cancel' within]
    limit := by
      unfold slack heapLimit
      omega
    codeRead := span_part fixed.read codePart (by dsimp only; omega)
    codeOwn := by
      rw [len]
      exact ownCode.field E.separator (E.code.length - E.separator) (by omega)
    codeAway := ((fixed.clear _ (by simp [EvalCall.ranges])).mono helperPart).mono_right codePart
    codeData := by
      rw [len]
      exact argument_drop within (by omega) codeAt
    flagsArg := by
      rw [r9, spend.flagsArg, Eval.Consensus.argument]
      bv_decide
    ecdsa := spend.ecdsa
    versionArg := by
      rw [at200, versionAt, spend.versionArg, versionWord]
      split <;> rfl
    checkerArg := at192 ▸ checker
    method := (h.work.read (object.own.head 8 (by decide)) (by
      simpa using object.away.reads.field 0 8 (show 0 + 8 ≤ 40 by decide))).trans object.method
    methodRead := by simpa using object.read.field 0 8 (by decide)
    methodOwn := fun i lt => h.work.old (object.own i (by omega))
    methodAway := (object.away.mono_right (Part.head (show 8 ≤ 40 by decide))).mono part
    entry := (h.work.read spend.entryOwn spend.entryAway.reads).trans spend.entry
    entryRead := spend.entryRead
    entryOwn := fun i lt => h.work.old (spend.entryOwn i lt)
    entryAway := spend.entryAway.mono part
    targetUser := by decide
    errArg := at208 ▸ errAt
    errSome := fixed.errSome
    errWrite := err_write fixed
    errOwn := h.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩
    errAway := fixed.errApart.mono helperPart
    errGuard := by rw [call.tls]; exact fixed.ses.away.mono fixed.errInside
    errLink := by
      rw [linkSlot]
      exact (fixed.errApart.mono (E.slot _ 8 (by decide))).symm
    outArg := at216 ▸ outAt
    outWrite := room'.store _ _ (by decide)
    outOwn := slotOwn _ _ (by decide)
    outAway := by
      rw [helperRange]
      exact SlotsApart.spots (r := (18446744073709485856#64, 65720)) (s := (178#64, 1)) (by decide)
    outGuard := by
      rw [call.tls]
      exact fixed.ses.away.mono (fixed.frame.slot 178#64 1 (by decide))
    outLink := by
      rw [linkSlot]
      exact SlotsApart.spots (r := (178#64, 1)) (s := (18446744073709551576#64, 8)) (by decide)
    outErr := fixed.errApart.mono (E.slot 178#64 1 (by decide)) }

/-- A call that keeps the blocks and changes only the stack keeps the
storage intact. -/
private theorem nested {rs : List (Word × Nat)} (h : HeapWork H S base m mine k)
    (keep : H.Keeps rs m heap) (inside : ∀ r ∈ rs, Part r S) (room : H.room heap j)
    (live : ∀ b n, 0 < n → H.block m b n → H.block heap b n)
    (taken : ∀ x, H.taken m x → H.taken heap x) : HeapWork H S base heap mine j where
  stack i lt := taken _ (h.stack i lt)
  keeps := h.keeps.trans (keep.parts fun r mem => ⟨S, List.mem_cons_self, inside r mem⟩)
  live b mem := live _ _ (h.usable b mem).2 (h.live b mem)
  fresh := h.fresh
  away := h.away
  apart := h.apart
  usable := h.usable
  room := room
  older b n pos old := live b n pos (h.older b n pos old)

/-- The status 23 as a word. -/
private theorem wide_status (x : Word)
    (h : ((x.truncate 32).zeroExtend 64).truncate 32 = (23 : BitVec 32)) :
    (x.truncate 32).zeroExtend 64 = 23#64 := by
  bv_decide

/-- The call returns the reference answer. -/
theorem Stage.check (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 21) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (call : Calling (E.sp - 32#64) fs g heap coreAMD64EvalCheckSigBase (evalEntry + 13704) u)
    (df : u.directionFlag = false) (r7 : u.regs 7 = nextPlace out rows)
    (r6 : u.regs 6 = nextPlace out rows + 24#64) (r2 : u.regs 2 = E.codeStart)
    (r1 : u.regs 1 = E.stop) (r9 : u.regs 9 = (E.flags.truncate 32).zeroExtend 64)
    (checker : readLE u.mem (E.sp - 32#64) 8 = E.checker)
    (versionAt : readLE u.mem (E.sp - 24#64) 4 = (E.version.truncate 32).zeroExtend 64)
    (errAt : readLE u.mem (E.sp - 16#64) 8 = E.err)
    (outAt : readLE u.mem (E.sp - 8#64) 8 = E.sp + 178#64)
    (next : ∀ v returned, CallSite (E.sp - 32#64) fs g (evalEntry + 13704) v →
      (v.regs 0).truncate 8 = (if returned then 1#8 else 0#8) →
      (returned = false → (v.regs 0).truncate 32 = 0#32) →
      readLE v.mem (E.sp + 180#64) 4 = readLE u.mem (E.sp + 180#64) 4 →
      (∀ e, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes = .error e
        →
        returned = false ∧ readLE v.mem E.err 4 = word 23) →
      (∀ bit, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes = .ok bit
        →
        returned = true ∧ readLE v.mem (E.sp + 178#64) 1 = if bit then 1#64 else 0#64) →
      Stage H S base start E mine k v.mem n old room last out cap (rows ++ [second] ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have request := checkRequest fixed spend within h call df r7 r6 r2 r1 r9 checker versionAt errAt
    outAt
  have part : Part (stackRange (helperSp E)) S := helperPart.trans fixed.frame.inside
  refine checkSigLive fixed.ses.cover sha secp faithful request
    (spend.spend.later fixed.ses.write h.work part) fun v answered live taken => ?_
  obtain ⟨site, keep, room', returned, result, bit, full, byte, code⟩ := answered
  have link : readLE u.mem (helperSp E + 184#64) 8 = evalEntry + 13704 := by
    have at184 : helperSp E + 184#64 = E.sp - 32#64 - 8 := by unfold helperSp; bv_omega
    have := call.link
    rwa [call.top, ← at184] at this
  have top : helperSp E + 192#64 = E.sp - 32#64 := by unfold helperSp; bv_omega
  rw [link, top, call.tls] at site
  have outPart : Part (E.sp + 178#64, 1) S := fixed.frame.slot 178#64 1 (by decide)
  have inS : ∀ r ∈ [stackRange (helperSp E), (E.err, 4), (E.sp + 178#64, 1)], Part r S := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨part, fixed.errInside, outPart⟩
  have stage : Stage H S base start E mine k v.mem n old room last out cap
      (rows ++ [second] ++ [row]) [] := by
    refine h.next fixed keep ?_ ?_ ?_ ?_ ?_ (nested h.work keep inS room' live taken)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, fun z mem => (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm, ?_⟩
      · rw [helperRange]
        exact List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709485856#64, 65720)])
          (by decide))
      · exact List.forall_mem_singleton.mp (spots_apart (os := [(178#64, 1)]) (by decide))
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fixed.apart.mono helperPart, fixed.errVec.symm,
        fixed.apart.mono (E.slot 178#64 1 (by decide))⟩
    · exact fun r mem => (h.away (inS r mem)).1
    · exact fun r mem b mem' => (h.away (inS r mem)).2 b (mem_stageBlocks mem')
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨E.range, by simp [EvalCall.ranges], helperPart⟩,
        ⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩,
        ⟨E.range, by simp [EvalCall.ranges], E.slot 178#64 1 (by decide)⟩⟩
  refine next v returned
    ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (call.kept j mem), site.tls,
      site.direction⟩ bit (full ·) ?_ ?_ ?_ stage
  · refine h.opcode fixed keep ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, (fixed.errApart.mono (E.slot 180#64 4 (by decide))).symm, ?_⟩
    · rw [helperRange]
      exact SlotsApart.spots (r := (18446744073709485856#64, 65720)) (s := (180#64, 4)) (by decide)
    · exact SlotsApart.spots (r := (178#64, 1)) (s := (180#64, 4)) (by decide)
  · intro e eq
    have no : returned = false := by rw [code.returns, eq]; rfl
    refine ⟨no, ?_⟩
    rw [low_half]
    have status := code.failure e eq
    rw [low_half] at status
    exact wide_status _ status
  · intro ok eq
    have yes : returned = true := by rw [code.returns, eq]; rfl
    refine ⟨yes, ?_⟩
    have := byte yes
    rw [(code.decision ok eq).1] at this
    rw [Btcd.RiscV.readByte, this]
    cases ok <;> rfl

end BtcLean.Impl.ISA.X86.Interpreter

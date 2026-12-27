import BtcLean.Impl.ISA.RV64.CoreEvalAnswerItem
import BtcLean.Impl.ISA.RV64.CoreEvalCheckArgs
import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalSpend
import BtcLean.Impl.ISA.RV64.CoreEvalTokenRead
import BtcLean.Impl.ISA.RV64.CoreHelperLinked

/-!
  # The signature check inside EvalScript on RV64

  CHECKSIG calls EvalChecksig with both operands and the script after the
  last OP_CODESEPARATOR. The proof of EvalChecksig is reused for the lower
  part of the shared stack.

  Checked claims:
  * `Stage.check`: the call returns the reference answer and keeps the
    state of the interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out table tx cache : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {g : Nat → Word}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The stack pointer in the body of EvalChecksig. -/
def helperSp (E : EvalCall) : Word := E.sp - 240#64

/-- The stack of the helper is the range below the frame. -/
theorem helperRange_eq :
    helperRange (helperSp E) = (E.sp + 18446744073709485840#64, 65776) := by
  refine Prod.ext ?_ rfl
  change E.sp - 240#64 - 65536#64 = E.sp + 18446744073709485840#64
  bv_omega

/-- It is part of the interpreter's stack. -/
theorem helperPart : Part (helperRange (helperSp E)) E.range := by
  rw [helperRange_eq]
  exact E.slot _ _ (by decide)

/-- An element is a valid operand. -/
theorem Stage.operand (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) {i : Nat}
    (lt : i < rows.length) {T : Word × Nat} (part : Part T S) :
    Operand p H T m (out + word (24 * i)) rows[i].ptr rows[i].bytes := by
  have fits := h.stack.fits
  obtain ⟨b, mem, inside⟩ := h.stack.header (i := i) (by omega)
  have own : b ∈ stageBlocks old room out cap rows temp ++ mine :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ mem)))
  have headerPart : Part (out + word (24 * i), 16) b := (Part.head (by decide)).trans inside
  have header := h.stack.rows i lt
  have span := h.span fixed (List.getElem_mem lt)
  have short := h.short _ (List.getElem_mem lt)
  refine ⟨by simpa using (h.header fixed lt).field 0 16 (by decide), ?_,
    h.work.owned (r := (out + word (24 * i), 16)) ⟨b, List.mem_cons_of_mem _ own, headerPart⟩,
    (((h.work.away b own).mono headerPart).symm).mono part, header.first, header.last, span.1, ?_,
    span.2.mono part, header.data, by omega⟩
  · have := h.even
    rw [word]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · by_cases none : rows[i].bytes = []
    · rw [none]
      exact fun i lt => absurd lt (Nat.not_lt_zero i)
    · obtain ⟨b, own', part'⟩ := header.inside none
      exact h.work.owned (r := (rows[i].ptr, rows[i].bytes.length)) ⟨b, List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
          (row_block (List.getElem_mem lt) own')))), part'⟩

/-- The storage session goes on at a later point with a part of the stack. -/
theorem later (h : Session p H lib S base cell) (work : HeapWork H S base m mine k)
    {T : Word × Nat} (part : Part T S) : Session p H lib T m cell :=
  ⟨h.cover, h.code work, (h.stack part).1, (h.stack part).2, h.slotRead, h.slot work,
    fun i lt => work.old (h.slotOwned i lt), h.slotAway.mono part, h.tls,
    fun i lt => work.old (h.guard i lt), h.away.mono part, h.last⟩

/-- The call of EvalChecksig. -/
def helperCall (E : EvalCall) (cell sig : Word) (flags : Script.Flags) (version : SigVersion)
    (g : Nat → Word) : HelperCall where
  sp := helperSp E
  sig := sig
  key := sig + 24#64
  checker := E.checker
  err := E.err
  out := E.sp + 202#64
  cell := cell
  back := evalEntry + 7352
  flags := flags
  version := version
  g := g

/-- The arguments meet the conditions of EvalChecksig. -/
private theorem checkRequest (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine k u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (args : CheckArgs E (nextPlace out rows) u) :
    HelperRequest p H u k (helperCall E cell (nextPlace out rows) flags version u.regs) second.ptr
      row.ptr E.codeStart table checkRule second.bytes row.bytes E.scriptCode := by
  have part : Part (helperRange (helperSp E)) S := helperPart.trans fixed.frame.inside
  have room' := fixed.frame.room fixed.ses
  have at240 : helperSp E + 240#64 = E.sp := BitVec.sub_add_cancel _ _
  have at248 : helperSp E + 248#64 = E.sp + 8#64 := by unfold helperSp; bv_omega
  have slotOwn (o : Word) (i : Nat) (fit : (o + 65776#64).toNat + i ≤ 67520) :
      H.Owned u.mem (E.sp + o) i :=
    h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, fixed.frame.slot o i fit⟩
  obtain ⟨ownCode, codeAt⟩ := h.scriptData fixed
  have fits := fixed.short spend.notTap
  have len : E.scriptCode.length = E.code.length - E.separator := List.length_drop
  have codePart : Part (E.codeStart, E.scriptCode.length) (E.data, E.code.length) := by
    refine Part.at_ (s := (E.data, E.code.length)) (word E.separator) _ ?_
    rw [X86.Counts.value (by omega), len, Nat.add_sub_cancel' within]
  have object := spend.spend.object
  have op1 := h.operand fixed (i := rows.length) (by simp) part
  have op2 := h.operand fixed (i := rows.length + 1) (by simp) part
  simp only [List.append_assoc, List.singleton_append, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_cons_zero] at op1
  have up : out + word (24 * (rows.length + 1)) = nextPlace out rows + 24#64 := by
    rw [nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (X86.Counts.add (24 * rows.length) 24).symm
  have pick : (rows ++ [second] ++ [row])[rows.length + 1]'(by simp) = row := by simp
  rw [up, pick] at op2
  have own8 : H.Owned base E.checker 8 := fun i lt => object.own i (by omega)
  exact {
    pc := args.pc
    top := args.top.trans at240.symm
    aligned := by
      have := fixed.frame.aligned
      change (E.sp - 240#64).toNat % 16 = 0
      rw [BitVec.toNat_sub]
      change (2 ^ 64 - 240 + E.sp.toNat) % 2 ^ 64 % 16 = 0
      omega
    kept := fun _ _ => rfl
    link := args.link
    even := by
      change (evalEntry + 7352).toNat % 2 = 0
      decide
    stack := by
      change H.Owned u.mem (helperRange (helperSp E)).1 _
      rw [helperRange_eq]
      exact slotOwn 18446744073709485840#64 65776 (by decide)
    requests := h.work.room
    sigVec := op1
    sigArg := args.sig
    sigSmall := h.short _ (by simp)
    keyVec := op2
    keyArg := args.key
    first := args.first
    last := by
      rw [args.last, len, EvalCall.stop, EvalCall.codeStart, BitVec.add_assoc]
      change _ = E.data + (BitVec.ofNat 64 _ + BitVec.ofNat 64 _)
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' within]
    limit := by
      unfold slack heapLimit
      omega
    codeRead := span_part fixed.read codePart ⟨_, fixed.ses.last⟩
    codeOwn := by
      rw [len]
      exact ownCode.field E.separator (E.code.length - E.separator) (by omega)
    codeAway := ((fixed.clear _ (by simp [EvalCall.ranges])).mono helperPart).mono_right codePart
    codeData := by
      rw [len]
      exact argument_drop within (by omega) codeAt
    flagsArg := args.flags.trans spend.flagsArg
    ecdsa := spend.ecdsa
    versionArg := args.version.trans spend.versionArg
    checkerArg := args.checker
    method := (h.work.read own8 (object.away.mono_right
      (Part.head (show 8 ≤ 40 by decide))).reads).trans object.method
    methodRead := first_access object.read object.even 8 (by decide) (by decide)
    methodOwn := fun i lt => h.work.old (own8 i lt)
    methodAway := (object.away.mono_right (Part.head (show 8 ≤ 40 by decide))).mono part
    entry := (h.work.read spend.entryOwn spend.entryAway.reads).trans spend.entry
    entryRead := spend.entryRead
    entryOwn := fun i lt => h.work.old (spend.entryOwn i lt)
    entryAway := spend.entryAway.mono part
    targetEven := by decide
    errArg := by
      change readLE u.mem (helperSp E + 240#64) 8 = _
      rw [at240]
      exact args.err
    errRead := by
      change DataAccess p.readable (helperSp E + 240#64) 8
      rw [at240]
      simpa using room'.load 0#64 8 (by decide) (by decide)
    errSome := fixed.errSome
    errWrite := err_write fixed
    errOwn := h.work.owned (r := (E.err, 4)) ⟨S, List.mem_cons_self, fixed.errInside⟩
    errAway := fixed.errApart.mono helperPart
    errGuard := fixed.ses.away.mono fixed.errInside
    errSlot := fixed.ses.slotAway.mono fixed.errInside
    outArg := by
      change readLE u.mem (helperSp E + 248#64) 8 = _
      rw [at248]
      exact args.out
    outRead := by
      change DataAccess p.readable (helperSp E + 248#64) 8
      rw [at248]
      exact room'.load 8#64 8 (by decide) (by decide)
    outWrite := room'.store 202#64 1 (by decide) (by decide)
    outOwn := slotOwn _ _ (by decide)
    outAway := by
      change Apart (helperRange (helperSp E)) _
      rw [helperRange_eq]
      exact SlotsApart.spots (r := (18446744073709485840#64, 65776)) (s := (202#64, 1)) (by decide)
    outGuard := fixed.ses.away.mono (fixed.frame.slot 202#64 1 (by decide))
    outSlot := fixed.ses.slotAway.mono (fixed.frame.slot 202#64 1 (by decide))
    outErr := fixed.errApart.mono (E.slot 202#64 1 (by decide)) }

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

/-- A half word is its own low half. -/
private theorem low_half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 8).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32 <;> simp (disch := omega)

/-- The status 23 as a word. -/
private theorem wide_status (x : Word)
    (h : ((x.truncate 32).zeroExtend 64).truncate 32 = (23 : BitVec 32)) :
    (x.truncate 32).zeroExtend 64 = 23#64 := by
  bv_decide

/-- The call returns the reference answer. -/
theorem Stage.check (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (fixed : EvalFixed p H lib S base start cell E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 21) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) []) (args : CheckArgs E (nextPlace out rows) u)
    (next : ∀ v returned, CallSite E.sp u.regs (evalEntry + 7352) v →
      v.regs 10 = (if returned then 1 else 0) →
      readLE v.mem (E.sp + 204#64) 4 = readLE u.mem (E.sp + 204#64) 4 →
      (∀ e, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes = .error e
        →
        returned = false ∧ readLE v.mem E.err 4 = word 23) →
      (∀ bit, Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes = .ok bit
        →
        returned = true ∧ readLE v.mem (E.sp + 202#64) 1 = if bit then 1#64 else 0#64) →
      Stage H S base start E mine k v.mem n old room last out cap (rows ++ [second] ++ [row]) [] →
      Served p lib post v) : Served p lib post u := by
  have request := checkRequest fixed spend within h args
  have part : Part (helperRange (helperSp E)) S := helperPart.trans fixed.frame.inside
  refine checkSig sha secp faithful (later fixed.ses h.work part) request
    (spend.spend.later fixed.ses.write h.work part) fun v answered live taken => ?_
  obtain ⟨site, keep, room', returned, result, full, byte, code⟩ := answered
  have top : helperSp E + 240#64 = E.sp := BitVec.sub_add_cancel _ _
  change CallSite (helperSp E + 240#64) _ _ _ at site
  rw [top] at site
  have outPart : Part (E.sp + 202#64, 1) S := fixed.frame.slot 202#64 1 (by decide)
  have inS : ∀ r ∈ [helperRange (helperSp E), (E.err, 4), (E.sp + 202#64, 1)], Part r S := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨part, fixed.errInside, outPart⟩
  have stage : Stage H S base start E mine k v.mem n old room last out cap
      (rows ++ [second] ++ [row]) [] := by
    refine h.next fixed keep ?_ ?_ ?_ ?_ ?_ (nested h.work keep inS room' live taken)
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, fun z mem => (fixed.errApart.mono (E.slots stageSlots_fit z mem)).symm, ?_⟩
      · change ∀ z ∈ _, Apart (helperRange (helperSp E)) z
        rw [helperRange_eq]
        exact List.forall_mem_singleton.mp (spots_apart (os := [(18446744073709485840#64, 65776)])
          (by decide))
      · exact List.forall_mem_singleton.mp (spots_apart (os := [(202#64, 1)]) (by decide))
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨fixed.apart.mono helperPart, fixed.errVec.symm,
        fixed.apart.mono (E.slot 202#64 1 (by decide))⟩
    · exact fun r mem => (h.away (inS r mem)).1
    · exact fun r mem b mem' => (h.away (inS r mem)).2 b (mem_stageBlocks mem')
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨E.range, by simp [EvalCall.ranges], helperPart⟩,
        ⟨(E.err, 4), by simp [EvalCall.ranges], .refl⟩,
        ⟨E.range, by simp [EvalCall.ranges], E.slot 202#64 1 (by decide)⟩⟩
  refine next v returned site full ?_ ?_ ?_ stage
  · refine keep.read (h.work.owned (r := (E.sp + 204#64, 4)) ⟨S, List.mem_cons_self,
      fixed.frame.slot 204#64 4 (by decide)⟩) (Clear.apart (r := (E.sp + 204#64, 4)) ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, (fixed.errApart.mono (E.slot 204#64 4 (by decide))).symm, ?_⟩
    · change Apart (helperRange (helperSp E)) _
      rw [helperRange_eq]
      exact SlotsApart.spots (r := (18446744073709485840#64, 65776)) (s := (204#64, 4)) (by decide)
    · exact SlotsApart.spots (r := (202#64, 1)) (s := (204#64, 4)) (by decide)
  · intro e eq
    have no : returned = false := by rw [code.returns]; exact congrArg _ eq
    refine ⟨no, ?_⟩
    rw [low_half]
    have status := code.failure e eq
    change (readLE v.mem E.err 4).truncate 32 = _ at status
    rw [low_half] at status
    exact wide_status _ status
  · intro ok eq
    have yes : returned = true := by rw [code.returns]; exact congrArg _ eq
    refine ⟨yes, ?_⟩
    have := byte yes
    change v.mem (E.sp + 202#64) = _ at this
    rw [(code.decision ok eq).1] at this
    rw [Btcd.RiscV.readByte, this]
    cases ok <;> rfl

end BtcLean.Impl.ISA.RV64.CoreEval

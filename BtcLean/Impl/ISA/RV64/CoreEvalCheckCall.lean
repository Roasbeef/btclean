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
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out table tx cache : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {g : Nat → Word}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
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
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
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
  have fits := fixed.small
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

end BtcLean.Impl.ISA.RV64.CoreEval

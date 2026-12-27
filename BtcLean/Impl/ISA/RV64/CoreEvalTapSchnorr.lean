import BtcLean.Impl.ISA.RV64.CheckSchnorrMain
import BtcLean.Impl.ISA.RV64.CoreEvalTapRanges

/-!
  # The Schnorr check behind CHECKSIG in a tapscript on RV64

  EvalChecksig ends a tapscript check with a tail call of the Schnorr check
  of the checker. At that point it has written its saved registers, the
  result byte and the budget, and it has restored the stack pointer of
  EvalScript. This module shows that the state then meets the conditions of
  CheckSchnorrSignature, with the extension of the leaf and the position of
  the last OP_CODESEPARATOR.

  Checked claims:
  * `schnorrRequest`: the state meets the conditions of the Schnorr check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.CoreTaproot (moves codeLater)
open CoreSpend
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Script.Interpreter (codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Point)
open Core.Bip341 (ExecData)
open ShaReply (argument)

set_option maxRecDepth 65536

/-- The stack pointer of CheckSchnorrSignature lies 208 bytes below the one of
EvalScript. -/
def schnorrSp (E : EvalCall) : Word := E.sp + 18446744073709551408#64

/-- The places of the Schnorr check: the operands of CHECKSIG, the execution
data and the status of EvalScript. -/
def tapPlaces (E : EvalCall) (P : SchnorrPlaces) (second row : StackRow) : SchnorrPlaces :=
  { P with
    sig := second.ptr
    len := word second.bytes.length
    key := row.ptr
    exec := E.exec
    err := E.err }

/-- The extension of the leaf at the reference state `s`. -/
def tapExtension (leaf : Hash256) (s : ExecState) : ScriptPathExtension :=
  { tapleafHash := leaf, codeSeparatorPosition := codeSeparatorPosition s }

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {t : State} {i j : Nat}
  {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context} {s : ExecState}
  {encode : Point → Vector UInt8 64}

/-- The stack block of the Schnorr check as a range of the frame. -/
theorem schnorrBlock :
    (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) =
      (E.sp + 18446744073709502000#64, 49616) := by
  rw [schnorrSp, BitVec.add_assoc]
  rfl

/-- It is the top of the stack of the helper. -/
theorem schnorrBlock_part :
    Part (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) (helperRange (helperSp E)) := by
  rw [schnorrBlock, helperRange_eq]
  have := Part.at_ (s := (E.sp + 18446744073709485840#64, 65776)) 16160#64 49616
    (by decide : (16160#64).toNat + 49616 ≤ 65776)
  rwa [BitVec.add_assoc] at this

/-- A word as a 32-bit position. -/
private theorem position_word (x : UInt32) : (word x.toNat).truncate 32 = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := x.toNat_lt
  simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt32.toNat_toBitVec]
  simp at this
  omega

/-- The state `t` of the tail call meets the conditions of the Schnorr check.
The stage holds in the memory of `t`, and `s` is the reference state behind
the execution data. -/
theorem schnorrRequest (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (tap : E.version = 3#64)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (h : Stage H S base start E mine k t.mem n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (held : ExecHeld start t.mem E.exec E.single s)
    (pc : t.pc = coreRV64CheckSchnorrSignatureBase) (top : t.regs 2 = E.sp)
    (link : t.regs 1 &&& ~~~1 = t.regs 1) (this : t.regs 10 = E.checker)
    (sigArg : t.regs 11 = second.ptr) (lenArg : t.regs 12 = word second.bytes.length)
    (keyArg : t.regs 13 = row.ptr) (keyLen : t.regs 14 = 32) (version : t.regs 15 = 3)
    (execArg : t.regs 16 = E.exec) (errArg : t.regs 17 = E.err)
    (size : row.bytes.length = 32) :
    CheckSchnorr.Request p lib (schnorrSp E) cell t (tapPlaces E P second row) ctx
      input output annex
      (some (tapExtension leaf s)) := by
  have ses := fixed.ses
  have work := h.work
  have room' := fixed.frame.room ses
  have sizeE : E.execSize = 121 := ite_eq_left tap
  have execIn := exec.inside
  have execOut := exec.apart
  rw [sizeE] at execIn execOut
  have blockFrame : Part (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) E.range :=
    schnorrBlock_part.trans helperPart
  have blockS : Part (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) S :=
    blockFrame.trans fixed.frame.inside
  have go := moves work blockS
  have spend := objects.spend
  have thisP := objects.this
  have field (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121) : Part (E.exec + o, i) (E.exec, 121) :=
    Part.at_ (s := (E.exec, 121)) o i fit
  have output : ∀ r ∈ outputCache E.exec, Part r S := fun q mem => by
    simp only [outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (field 88#64 32 (by decide)).trans execIn
    · exact (field 120#64 1 (by decide)).trans execIn
  have cacheClear {a : Word} {i : Nat} (away : Apart S (a, i)) :
      Clear (outputCache E.exec) a i :=
    Clear.apart (r := (a, i)) fun q mem => away.mono (output q mem)
  have use {a : Word} {i : Nat} (own : HeldRange p H S base a i) : H.Owned t.mem a i :=
    fun j lt => work.old ((own.1.2 j lt).2)
  have both {a : Word} {i : Nat} (away : Apart S (a, i)) (own : H.Owned t.mem a i) :
      Clear (tapPlaces E P second row).spare a i := fun q mem =>
    (List.mem_append.mp mem).elim (cacheClear away q) (spend.idleMiss own q)
  have kind : CheckSchnorr.Class p lib (schnorrSp E) cell t.mem (tapPlaces E P second row)
      ctx.cache := spend.classAt ses.write work blockS ses.guard rfl rfl rfl output
  have op1 := h.operand fixed hi (Part.refl (r := S))
  rw [si] at op1
  have op2 := h.operand fixed hj (Part.refl (r := S))
  rw [sj] at op2
  have lenNat : (word second.bytes.length).toNat = second.bytes.length := by
    have := h.short second (si ▸ List.getElem_mem hi)
    simp only [word, BitVec.toNat_ofNat]
    omega
  have given : ExecData p.readable CheckSchnorr.block (schnorrSp E) t.mem E.exec ctx.index
      ctx.tx.body annex (some (tapExtension leaf s)) := by
    have still (o : Word) (i : Nat) (fit : ∃ z ∈ execStill, (o - z.1).toNat + i ≤ z.2) :=
      held.read o i fit
    refine ⟨⟨span_part ses.read execIn ⟨_, ses.last⟩, (execOut.mono blockFrame).reads⟩,
      objects.even, ?_, ?_, fun a some => ?_, fun lt => ?_, fun e some => ?_⟩
    · rw [still 40#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
      exact objects.checked
    · rw [still 41#64 1 ⟨(40#64, 40), by simp [execStill], by decide⟩]
      exact objects.present
    · rw [held.argument 42#64 32#64 ⟨(40#64, 40), by simp [execStill], by decide⟩]
      exact objects.annexed a some
    · exact held.filled _ (objects.single.trans (ite_eq_left lt))
    · cases some
      refine ⟨?_, ?_, rfl, held.ready, ?_⟩
      · have := still 0#64 1 ⟨(0#64, 33), by simp [execStill], by decide⟩
        rw [BitVec.add_zero] at this
        rw [this]
        exact objects.hashed
      · rw [held.argument 1#64 32#64 ⟨(0#64, 33), by simp [execStill], by decide⟩]
        exact objects.hash
      · rw [held.separator]
        exact position_word _
  have code {b : Word} {image : Array (BitVec 8)} := codeLater (a := b) (code := image)
    ses.write work
  have blockAt := schnorrBlock (E := E)
  obtain ⟨start', length⟩ := Prod.mk.inj blockAt
  exact {
    pc := pc
    top := by rw [top, schnorrSp, BitVec.add_assoc]; simp
    texts := ⟨fun R mem => code (spend.texts.routines R mem),
      fun k => code (spend.texts.services k)⟩
    stack := by
      refine ⟨?_, ?_, ?_⟩
      · have := fixed.frame.aligned
        rw [schnorrSp, BitVec.toNat_add]
        change (E.sp.toNat + 18446744073709551408) % 2 ^ 64 % 16 = 0
        omega
      · rw [start', length]
        exact room'.span _ _ (by decide)
      · rw [start', length]
        exact room'.own _ _ (by decide)
    globals := by
      refine ⟨⟨fun k => code (spend.secp.code k), (go.read spend.table).trans spend.secp.got,
        spend.secp.gotRead, (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead, ?_,
        spend.secp.contextRead⟩, (go.range _ _ spend.table).2, (go.range _ _ spend.slot).2,
        (go.range _ _ spend.context).2, ⟨ses.slotRead.2, (ses.slotAway.mono blockS).reads⟩,
        ses.slot work, ⟨ses.tls.2, (ses.away.mono blockS).reads⟩, ses.tls.1⟩
      exact fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt)
    link := link
    thisArg := this.trans thisP.symm
    sigArg := sigArg
    lenArg := lenArg
    keyArg := keyArg
    keyLenArg := keyLen
    versionArg := version
    execArg := execArg
    errArg := errArg
    operands := {
      checker := go.range _ _ spend.checker
      checkerEven := spend.checkerEven
      first := (go.read (spend.checker.head 8 (by decide))).trans spend.first
      body := (go.read (spend.checker.field 8 8 (by decide))).trans spend.body
      index := (congrArg (·.truncate 32) (go.read (spend.checker.field 20 4 (by decide)))).trans
        spend.index
      data := (go.read (spend.checker.field 32 8 (by decide))).trans spend.data
      present := spend.present
      entry := go.range _ _ spend.verifyEntry
      entryEven := spend.verifyEven
      signature := by
        change StackBlock.Foreign _ _ _ second.ptr (word second.bytes.length).toNat
        rw [lenNat]
        exact ⟨op1.readData, (op1.awayData.mono blockS).reads⟩
      key := by
        change StackBlock.Foreign _ _ _ row.ptr 32
        rw [← size]
        exact ⟨op2.readData, (op2.awayData.mono blockS).reads⟩
      transaction := spend.transaction.move go
      prepared := spend.prepared.move go
      given
      cacheTable := ⟨cacheClear ((CoreTaproot.HeldRange.apart spend.checker).mono_right
        (.head (by decide))),
        cacheClear (CoreTaproot.HeldRange.apart spend.verifyEntry)⟩
      cacheSignature := by
        change Clear _ second.ptr (word second.bytes.length).toNat
        rw [lenNat]
        exact both op1.awayData op1.ownData }
    kind
    tagArea := go.range _ _ spend.tagArea
    tag := spend.tag.moved (go.argument spend.tagArea)
    thirteen := go.range _ _ spend.constants.thirteen
    inputInverse := (go.read spend.constants.thirteen).trans spend.constants.inputInverse
    five := go.range _ _ spend.constants.five
    outputInverse := (go.read spend.constants.five).trans spend.constants.outputInverse
    cacheWrite := by
      change Span p.writable (E.exec + 88#64) 33
      exact span_part ses.write ((field 88#64 33 (by decide)).trans execIn) ses.gap
    idle := spend.idleAt work blockS
    idleExec := spend.idleMiss (work.owned ⟨S, List.mem_cons_self, execIn⟩)
    cacheGuard := ⟨both ses.away fun i lt => work.old (ses.guard i lt),
      both ses.slotAway fun i lt => work.old (ses.slotOwned i lt)⟩
    cacheContext := ⟨both (CoreTaproot.HeldRange.apart spend.table) (use spend.table),
      both (CoreTaproot.HeldRange.apart spend.slot) (use spend.slot),
      both (CoreTaproot.HeldRange.apart spend.context) (use spend.context)⟩
    errArea := fun _ => by
      change DataAccess p.writable E.err 4 ∧
        StackBlock.Away CheckSchnorr.block (schnorrSp E) E.err 4 ∧ _ ∧ _
      refine ⟨err_write fixed, (fixed.errApart.mono blockFrame).reads,
        (ses.away.mono fixed.errInside).reads, ?_⟩
      have := exec.err tap
      rw [sizeE] at this
      exact this.symm.reads }

end BtcLean.Impl.ISA.RV64.CoreEval

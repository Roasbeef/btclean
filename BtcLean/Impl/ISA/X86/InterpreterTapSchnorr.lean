import BtcLean.Impl.ISA.Core.ExecUpdate
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CheckSchnorrMain
import BtcLean.Impl.ISA.X86.HasherRoom
import BtcLean.Impl.ISA.X86.InterpreterTapRequest

/-!
  # The Schnorr check behind CHECKSIG in a tapscript on x86-64

  EvalChecksig ends a tapscript check with a tail call of the Schnorr check
  of the checker. At that point it has written its own stack, the result
  byte, the budget and two of its stack arguments. This module shows that the
  state then meets the conditions of CheckSchnorrSignature, with the
  extension of the leaf and the position of the last OP_CODESEPARATOR.

  Checked claims:
  * `tailHeld`: the execution data agrees with the reference state after the
    budget is lowered.
  * `tail_link`: the return link of the helper keeps its value.
  * `schnorrRequest`: the state meets the conditions of the Schnorr check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (stackRange span_part)
open BtcLean.Impl.ISA.X86.CoreTaproot (Caller moves codeLater)
open BtcLean.Script (Context ExecState CheckContext)
open BtcLean.Script.Interpreter (codeSeparatorPosition)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Point)
open Core.Bip341 (ExecData Leaf)
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {t : State} {o back : Word} {i j : Nat}
  {P : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {output : TxOut}
  {annex : Option (List UInt8)} {leaf : Hash256} {c : Context} {s : ExecState}
  {encode : Point → Vector UInt8 64}

/-- The return link of CheckSchnorrSignature is 152 bytes above this
address. -/
def schnorrSp (E : EvalCall) : Word := E.sp + 18446744073709551424#64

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

/-- What EvalChecksig may write before the tail call or the return: its
stack, the result byte, the budget, the two stack arguments of the Schnorr
check and the status. -/
def tailRanges (E : EvalCall) (o : Word) : List (Word × Nat) :=
  [stackRange (helperSp E), (E.sp + o, 1), (E.exec + 80#64, 8),
    (E.sp + 18446744073709551592#64, 8), (E.sp + 18446744073709551584#64, 8), (E.err, 4)]

/-- The stack block of the Schnorr check. -/
theorem schnorrBlock :
    (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) =
      (E.sp + 18446744073709502040#64, 49560) := by
  rw [schnorrSp, BitVec.add_assoc]
  rfl

/-- It is part of the frame. -/
theorem schnorrBlock_part :
    Part (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) E.range := by
  rw [schnorrBlock]
  exact E.slot _ _ (by decide)

/-- Each written place other than the budget and the status lies in the
frame. -/
theorem tailRanges_frame {r : Word × Nat} (place : OutSlot o) (mem : r ∈ tailRanges E o)
    (other : r ≠ (E.exec + 80#64, 8)) (status : r ≠ (E.err, 4)) :
    Part r E.range := by
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact helperPart
  · exact E.slot _ _ (by rcases place with rfl | rfl <;> decide)
  · exact absurd rfl other
  · exact E.slot _ _ (by decide)
  · exact E.slot _ _ (by decide)
  · exact absurd rfl status

/-- Each written place lies on the shared stack. -/
theorem tailRanges_part (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) {r : Word × Nat} (mem : r ∈ tailRanges E o) :
    Part r S := by
  by_cases eq : r = (E.exec + 80#64, 8)
  · rw [eq]
    exact (execPart exec tap 80#64 8 (by decide)).1
  by_cases status : r = (E.err, 4)
  · rw [status]
    exact fixed.errInside
  · exact (tailRanges_frame place mem eq status).trans fixed.frame.inside

/-- Each written place is apart from the execution data or in its budget. -/
theorem tailRanges_exec (exec : EvalExec S E) (tap : E.version = 3#64) (place : OutSlot o)
    {r : Word × Nat} (mem : r ∈ tailRanges E o) :
    Apart r (E.exec, 121) ∨ Part r (E.exec + 36#64, 4) ∨ Part r (E.exec + 80#64, 41) := by
  by_cases eq : r = (E.exec + 80#64, 8)
  · rw [eq]
    exact .inr (.inr (Part.head (by decide)))
  have size : E.execSize = 121 := ite_eq_left tap
  by_cases status : r = (E.err, 4)
  · have err := exec.err tap
    rw [size] at err
    rw [status]
    exact .inl err.symm
  · have apart := exec.apart
    rw [size] at apart
    exact .inl (apart.symm.mono_right (tailRanges_frame place mem eq status) |>.symm)

/-- A place apart from the frame, the budget and the status keeps its
bytes. -/
theorem tail_read {a : Word} {i : Nat} (place : OutSlot o) (keep : Changes (tailRanges E o) m heap)
    (frame : Apart E.range (a, i)) (budget : Apart (E.exec + 80#64, 8) (a, i))
    (err : Apart (E.err, 4) (a, i)) : readLE heap a i = readLE m a i := by
  refine keep.read (Clear.apart (r := (a, i)) fun q mem => ?_)
  by_cases eq : q = (E.exec + 80#64, 8)
  · rw [eq]; exact budget
  by_cases status : q = (E.err, 4)
  · rw [status]; exact err
  · exact frame.mono (tailRanges_frame place mem eq status)

/-- A word as a 32-bit position. -/
private theorem position_word (x : UInt32) : (word x.toNat).truncate 32 = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have := x.toNat_lt
  simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt32.toNat_toBitVec]
  simp at this
  omega

/-- After the stores before the tail call the execution data agrees with
the reference state whose budget is `weight`. -/
theorem tailHeld {weight : Int} (exec : EvalExec S E) (tap : E.version = 3#64)
    (place : OutSlot o) (held : ExecHeld start m E.exec E.single s)
    (keep : Changes (tailRanges E o) m heap)
    (budget : readLE heap (E.exec + 80#64) 8 = BitVec.ofInt 64 weight) :
    ExecHeld start heap E.exec E.single { s with validationWeight := weight } := by
  have size : E.execSize = 121 := ite_eq_left tap
  have apart := exec.apart
  rw [size] at apart
  have err := exec.err tap
  rw [size] at err
  have field (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121)
      (gap : SlotsApart (80#64, 8) (o, i)) : readLE heap (E.exec + o) i = readLE m (E.exec + o) i :=
    tail_read place keep (apart.mono_right (Part.at_ (s := (E.exec, 121)) o i fit)) gap.spots
      (err.symm.mono_right (Part.at_ (s := (E.exec, 121)) o i fit))
  have cache (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121) (gap : SlotsApart (80#64, 8) (o, i))
      (len : Word) (eq : len.toNat = i) :
      argument heap (E.exec + o) len = argument m (E.exec + o) len := by
    refine keep.argument (Clear.apart (r := (E.exec + o, len.toNat)) fun q mem => ?_)
    rw [eq]
    by_cases same : q = (E.exec + 80#64, 8)
    · rw [same]; exact gap.spots
    by_cases status : q = (E.err, 4)
    · rw [status]; exact err.symm.mono_right (Part.at_ (s := (E.exec, 121)) o i fit)
    · exact (apart.mono_right (Part.at_ (s := (E.exec, 121)) o i fit)).mono
        (tailRanges_frame place mem same status)
  refine held.stores keep (fun r mem => tailRanges_exec exec tap place mem) ?_ budget ?_
  · exact (field 36#64 4 (by decide) (by decide)).trans held.separator
  · intro hash some
    rw [field 120#64 1 (by decide) (by decide), cache 88#64 32 (by decide) (by decide) 32#64 rfl]
    exact held.filled hash some

/-- The return link of the helper keeps its value. -/
theorem tail_link (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64) (place : OutSlot o) (keep : Changes (tailRanges E o) m heap) :
    readLE heap (helperSp E + 184#64) 8 = readLE m (helperSp E + 184#64) 8 := by
  have size : E.execSize = 121 := ite_eq_left tap
  have execOut := exec.apart
  rw [size] at execOut
  have slot184 : helperSp E + 184#64 = E.sp + 18446744073709551576#64 := by
    unfold helperSp; bv_omega
  refine keep.read (Clear.apart (r := (helperSp E + 184#64, 8)) fun q mem => ?_)
  rw [slot184]
  simp only [tailRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [helperRange]
    exact SlotsApart.spots (r := (18446744073709485856#64, 65720))
      (s := (18446744073709551576#64, 8)) (by decide)
  · exact SlotsApart.spots (r := (o, 1)) (s := (18446744073709551576#64, 8))
      (by rcases place with rfl | rfl <;> decide)
  · exact ((execOut.mono_right (Part.at_ (s := (E.exec, 121)) 80#64 8
      (by decide : (80#64).toNat + 8 ≤ 121))).mono
      (E.slot 18446744073709551576#64 8 (by decide))).symm
  · exact SlotsApart.spots (r := (18446744073709551592#64, 8))
      (s := (18446744073709551576#64, 8)) (by decide)
  · exact SlotsApart.spots (r := (18446744073709551584#64, 8))
      (s := (18446744073709551576#64, 8)) (by decide)
  · exact (fixed.errApart.mono (E.slot 18446744073709551576#64 8 (by decide))).symm

/-- The state of the tail call meets the conditions of the Schnorr check. The
memory `m` is the one at the call of EvalChecksig, and `s` is the reference
state behind the budget. -/
theorem schnorrRequest (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (tap : E.version = 3#64)
    (objects : TapSigning p H lib S base start E P ctx input output annex leaf c encode)
    (h : Stage H S base start E mine k m n old room last out cap rows [])
    (hi : i < rows.length) (hj : j < rows.length) (si : rows[i] = second) (sj : rows[j] = row)
    (place : OutSlot o) (user : back.toNat < 2 ^ 47)
    (link : readLE m (helperSp E + 184#64) 8 = back)
    (keep : Changes (tailRanges E o) m t.mem) (held : ExecHeld start t.mem E.exec E.single s)
    (execT : readLE t.mem (E.sp + 18446744073709551584#64) 8 = E.exec)
    (errT : readLE t.mem (E.sp + 18446744073709551592#64) 8 = E.err)
    (pc : t.pc = coreAMD64CheckSchnorrSignatureBase) (top : t.regs 4 = helperSp E + 184#64)
    (df : t.directionFlag = false) (tls : t.fsBase = fs) (this : t.regs 7 = E.checker)
    (sigArg : t.regs 6 = second.ptr) (lenArg : t.regs 2 = word second.bytes.length)
    (keyArg : t.regs 1 = row.ptr) (keyLen : t.regs 8 = 32)
    (version : (t.regs 9).truncate 32 = 3) (size : row.bytes.length = 32) :
    CheckSchnorr.Request p lib (schnorrSp E) t (tapPlaces E P second row) ctx input output annex
      (some (tapExtension leaf s)) := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have sizeE : E.execSize = 121 := ite_eq_left tap
  have execIn := exec.inside
  have execOut := exec.apart
  rw [sizeE] at execIn execOut
  have blockS : Part (schnorrSp E + CheckSchnorr.block.1, CheckSchnorr.block.2) S :=
    schnorrBlock_part.trans fixed.frame.inside
  have keepS : Changes [S] m t.mem :=
    keep.parts fun r mem => ⟨S, List.mem_cons_self, tailRanges_part fixed exec tap place mem⟩
  have writeS : ∀ r ∈ [S], UserSpan p.writable r.1 r.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fixed.ses.write
  have work := h.work.changes keepS fun r mem =>
    ⟨S, List.mem_cons_self, List.mem_singleton.mp mem ▸ .refl⟩
  have go := moves (p := p) work blockS
  have spend := objects.spend
  have thisP := objects.this
  have at152 : schnorrSp E + 152#64 = helperSp E + 184#64 := by
    unfold schnorrSp helperSp; bv_omega
  have at160 : schnorrSp E + 160#64 = E.sp + 18446744073709551584#64 := by
    unfold schnorrSp; rw [BitVec.add_assoc]; rfl
  have at168 : schnorrSp E + 168#64 = E.sp + 18446744073709551592#64 := by
    unfold schnorrSp; rw [BitVec.add_assoc]; rfl
  have slot184 : helperSp E + 184#64 = E.sp + 18446744073709551576#64 := by
    unfold helperSp; bv_omega
  have field (o : Word) (i : Nat) (fit : o.toNat + i ≤ 121) : Part (E.exec + o, i) (E.exec, 121) :=
    Part.at_ (s := (E.exec, 121)) o i fit
  have linkT : readLE t.mem (helperSp E + 184#64) 8 = back :=
    (tail_link fixed exec tap place keep).trans link
  have output : ∀ r ∈ outputCache E.exec, Part r S := fun q mem => by
    simp only [outputCache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (field 88#64 32 (by decide)).trans execIn
    · exact (field 120#64 1 (by decide)).trans execIn
  have cacheClear {a : Word} {i : Nat} (away : Apart S (a, i)) :
      Clear (outputCache E.exec) a i :=
    Clear.apart (r := (a, i)) fun q mem => away.mono (output q mem)
  have use {a : Word} {i : Nat} (own : Caller p H S base a i) : H.Owned m a i :=
    fun j lt => h.work.old (Caller.owned own j lt)
  have both {a : Word} {i : Nat} (away : Apart S (a, i)) (own : H.Owned m a i) :
      Clear (tapPlaces E P second row).spare a i := fun q mem =>
    (List.mem_append.mp mem).elim (cacheClear away q) (spend.idleMiss own q)
  have op1 := h.operand fixed hi (Part.refl (r := S))
  rw [si] at op1
  have op2 := h.operand fixed hj (Part.refl (r := S))
  rw [sj] at op2
  have lenNat : (word second.bytes.length).toNat = second.bytes.length := by
    have := h.short second (si ▸ List.getElem_mem hi)
    simp only [word, BitVec.toNat_ofNat]
    omega
  have stackSafe (a : Word) (i : Nat) (away : Apart S (a, i)) :
      StackBlock.Away CheckSchnorr.block (schnorrSp E) a i := (away.mono blockS).reads
  have given : ExecData (Hasher.user p) CheckSchnorr.block (schnorrSp E) t.mem E.exec ctx.index
      ctx.tx.body annex (some (tapExtension leaf s)) := by
    have still (o : Word) (i : Nat) (fit : ∃ z ∈ execStill, (o - z.1).toNat + i ≤ z.2) :=
      held.read o i fit
    refine ⟨⟨span_part fixed.ses.read execIn (by decide : 121 < 2 ^ 47),
      (execOut.mono schnorrBlock_part).reads⟩, objects.even, ?_, ?_, fun a some => ?_,
      fun lt => ?_, fun e some => ?_⟩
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
  exact {
    pc := pc
    top := top.trans at152.symm
    direction := df
    texts := by
      have code {b : Word} {image : Array (BitVec 8)} := codeLater (a := b) (code := image)
        fixed.ses.write h.work
      exact CheckSchnorr.Texts.after ⟨code spend.texts.check, code spend.texts.ctor,
        code spend.texts.hash, code spend.texts.verify, fun k => code (spend.texts.services k)⟩
        keepS writeS
    room := room'.nested _ (by decide) (by decide) (by decide)
    globals := by
      refine ⟨⟨fun k => ?_, (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead,
        fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt),
        spend.secp.contextRead⟩, (go.range _ _ spend.slot).2, (go.range _ _ spend.context).2,
        ?_, ?_⟩
      · have now := codeLater fixed.ses.write h.work (spend.secp.code k)
        exact ⟨keepS.mapped (Clear.single (fixed.ses.write.apart now.2)) now.1, now.2⟩
      · rw [tls]; exact fixed.ses.tls
      · rw [tls]; exact (fixed.ses.away.mono blockS).reads
    link := by rw [at152, linkT]; exact user
    thisArg := this.trans thisP.symm
    sigArg := sigArg
    lenArg := lenArg
    keyArg := keyArg
    keyLenArg := keyLen
    versionArg := by rw [version]; rfl
    execArg := by rw [at160, execT]; rfl
    errArg := by rw [at168, errT]; rfl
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
        exact ⟨op1.readData, stackSafe _ _ op1.awayData⟩
      key := by
        change StackBlock.Foreign _ _ _ row.ptr 32
        rw [← size]
        exact ⟨op2.readData, stackSafe _ _ op2.awayData⟩
      transaction := spend.transaction.move go
      prepared := spend.prepared.move go
      given
      cacheTable := ⟨cacheClear ((Caller.apart spend.checker).mono_right (.head (by decide))),
        cacheClear (Caller.apart spend.verifyEntry)⟩
      cacheSignature := by
        change Clear _ second.ptr (word second.bytes.length).toNat
        rw [lenNat]
        exact both op1.awayData op1.ownData }
    kind := by
      rw [tls]
      exact spend.classAt fixed.ses.write work blockS fixed.ses.guard rfl rfl rfl output
    tagArea := go.range _ _ spend.tagArea
    tag := spend.tag.moved (go.argument spend.tagArea)
    cacheWrite := by
      change UserSpan p.writable (E.exec + 88#64) 33
      exact span_part fixed.ses.write ((field 88#64 33 (by decide)).trans execIn)
        (by decide : 33 < 2 ^ 47)
    idle := spend.idleAt work blockS
    idleExec := spend.idleMiss (h.work.owned ⟨S, List.mem_cons_self, execIn⟩)
    cacheGuard := by
      rw [tls]
      exact both fixed.ses.away fun i lt => h.work.old (fixed.ses.guard i lt)
    cacheContext := ⟨both (Caller.apart spend.slot) (use spend.slot),
      both (Caller.apart spend.context) (use spend.context)⟩
    errArea := fun _ => by
      change UserSpan p.writable E.err 4 ∧
        StackBlock.Away CheckSchnorr.block (schnorrSp E) E.err 4 ∧ _ ∧ _
      rw [tls]
      refine ⟨err_write fixed, (fixed.errApart.mono schnorrBlock_part).reads,
        (fixed.ses.away.mono fixed.errInside).reads, ?_⟩
      have := exec.err tap
      rw [sizeE] at this
      exact this.symm.reads }

end BtcLean.Impl.ISA.X86.Interpreter

import BtcLean.Impl.ISA.RV64.CheckSchnorrMain
import BtcLean.Impl.ISA.RV64.CoreProgramExit
import BtcLean.Impl.ISA.RV64.CoreTaprootPlaces
import BtcLean.Impl.ISA.RV64.CoreTaprootSpending

/-!
  # The Schnorr check inside RV64 VerifyWitnessProgram

  The key path calls CheckSchnorrSignature with the execution data of the
  frame. The proof of CheckSchnorrSignature is reused for the part of the
  shared stack below the frame.

  Checked claims:
  * The arguments and the objects of the spend meet the conditions of the
    callee.
  * The callee returns the verdict of the reference. It changes only the
    status word, its own stack and the output cache.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Core (SchnorrPlaces SchnorrOperands outputCache)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.Bip341 (ExecData)
open Core.SecpParse (Faithful)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

/-- The stack pointer of the check, 208 bytes below the frame. -/
def checkSp (C : ProgramCall) : Word := C.sp + 18446744073709551408#64

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)} {u : State}
  {post : State → Prop} {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {annex : Option (List UInt8)}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The stack block of the check. -/
theorem range_eq :
    (checkSp C + CheckSchnorr.block.1, CheckSchnorr.block.2) =
      (C.sp + 18446744073709502000#64, 49616) := by
  rw [checkSp, BitVec.add_assoc]
  rfl

/-- The registers at the entry of the check. -/
structure Asked (C : ProgramCall) (P : SchnorrPlaces) (u : State) : Prop where
  /-- Control is at the check. -/
  pc : u.pc = CheckSchnorr.here
  /-- The stack pointer of the body. -/
  top : u.regs 2 = C.sp
  /-- The return address. -/
  link : u.regs 1 = programEntry + 1054
  /-- A0 is the checker. -/
  this : u.regs 10 = P.this
  /-- A1 is the signature. -/
  sig : u.regs 11 = P.sig
  /-- A2 is its length. -/
  len : u.regs 12 = P.len
  /-- A3 is the key. -/
  key : u.regs 13 = P.key
  /-- A4 is the length of the key. -/
  keyLen : u.regs 14 = 32
  /-- A5 is the version for the key path. -/
  version : u.regs 15 = 2
  /-- A6 is the execution data. -/
  exec : u.regs 16 = P.exec
  /-- A7 is the status pointer. -/
  err : u.regs 17 = P.err

/-- The call meets the conditions of CheckSchnorrSignature. -/
private theorem request (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem vals [])
    (asked : Asked C P u)
    (sigRead : Span p.readable P.sig P.len.toNat) (sigAway : Apart S (P.sig, P.len.toNat))
    (sigOwn : H.Owned u.mem P.sig P.len.toNat)
    (given : ExecData p.readable CheckSchnorr.block (checkSp C) u.mem P.exec ctx.index
      ctx.tx.body annex none) :
    CheckSchnorr.Request p lib (checkSp C) C.cell u P ctx input out annex none := by
  have fixed := world.fixed
  have room := fixed.room
  have ses := fixed.ses
  obtain ⟨this, keyAt, execAt, errAt⟩ := at_
  have blockFit : programShape.Fits [(18446744073709502000#64, 49616)] := by decide
  have blockIn : (C.sp + 18446744073709502000#64, 49616) ∈
      spots C.sp [(18446744073709502000#64, 49616)] := by simp [spots]
  have part : Part (checkSp C + CheckSchnorr.block.1, CheckSchnorr.block.2) S := by
    rw [range_eq]
    exact fixed.stacked blockFit _ blockIn
  obtain ⟨start, length⟩ := Prod.mk.inj (range_eq (C := C))
  have work : HeapWork H S base u.mem mine k := by simpa using h.work
  have go := moves work part
  obtain ⟨_, trail, -⟩ := h.trail
  have key := world.program.now trail
  have cache : outputCache P.exec = spots C.sp [(640#64, 32), (672#64, 1)] := by
    rw [execAt]
    simp only [outputCache, spots, List.map_cons, List.map_nil, BitVec.add_assoc]
    rfl
  have cacheFit : programShape.Fits [(640#64, 32), (672#64, 1)] := by decide
  have cacheClear {a : Word} {n : Nat} (away : Apart S (a, n)) :
      Clear (outputCache P.exec) a n := by
    rw [cache]
    exact Clear.apart (r := (a, n)) fun q mem => away.mono (fixed.stacked cacheFit q mem)
  have output : ∀ r ∈ outputCache P.exec, Part r S := fun r mem =>
    fixed.stacked cacheFit r (cache ▸ mem)
  have use {a : Word} {n : Nat} (own : HeldRange p H S base a n) : H.Owned u.mem a n :=
    fun i lt => work.old ((own.1.2 i lt).2)
  have both {a : Word} {n : Nat} (away : Apart S (a, n)) (own : H.Owned u.mem a n) :
      Clear P.spare a n := fun q mem =>
    (List.mem_append.mp mem).elim (cacheClear away q) (spend.idleMiss own q)
  have kind : CheckSchnorr.Class p lib (checkSp C) C.cell u.mem P ctx.cache :=
    spend.classAt ses.write work part ses.guard rfl rfl rfl output
  have execOwn : H.Owned u.mem (C.sp + 552#64) 121 :=
    work.owned (r := (C.sp + 552#64, 121)) ⟨S, List.mem_cons_self,
      fixed.stacked (os := [(552#64, 121)]) (by decide) _ (by simp [spots])⟩
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have errGap {os : List (Word × Nat)} (fit : programShape.Fits os) :
      ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
    (fixed.apart _ own).mono (programShape.slots fit q mem)
  have code {b : Word} {image : Array (BitVec 8)} := codeLater (a := b) (code := image)
    ses.write work
  exact {
    pc := asked.pc
    top := by rw [asked.top, checkSp, BitVec.add_assoc]; simp
    texts := ⟨fun R mem => code (spend.texts.routines R mem),
      fun k => code (spend.texts.services k)⟩
    stack := by
      refine ⟨room.even _ 16 ⟨dvd_refl _, by decide⟩, ?_, ?_⟩
      · rw [start, length]
        exact room.span _ _ (by decide)
      · rw [start, length]
        exact room.own _ _ (by decide)
    globals := by
      refine ⟨⟨fun k => code (spend.secp.code k), (go.read spend.table).trans spend.secp.got,
        spend.secp.gotRead, (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead, ?_,
        spend.secp.contextRead⟩, (go.range _ _ spend.table).2, (go.range _ _ spend.slot).2,
        (go.range _ _ spend.context).2, ⟨ses.slotRead.2, (ses.slotAway.mono part).reads⟩,
        ses.slot work, ⟨ses.tls.2, (ses.away.mono part).reads⟩, ses.tls.1⟩
      exact fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt)
    link := by rw [asked.link]; decide
    thisArg := asked.this
    sigArg := asked.sig
    lenArg := asked.len
    keyArg := asked.key
    keyLenArg := asked.keyLen
    versionArg := asked.version
    execArg := asked.exec
    errArg := asked.err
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
      signature := ⟨sigRead, (sigAway.mono part).reads⟩
      key := by
        rw [keyAt]
        refine ⟨size ▸ key.readData, ?_⟩
        have clear := key.clearData _ List.mem_cons_self
        rw [size] at clear
        refine (clear.mono ?_).reads
        rw [range_eq]
        exact programShape.slots blockFit _ blockIn
      transaction := spend.transaction.move go
      prepared := spend.prepared.move go
      given
      cacheTable := ⟨cacheClear ((HeldRange.apart spend.checker).mono_right (.head (by decide))),
        cacheClear (HeldRange.apart spend.verifyEntry)⟩
      cacheSignature := both sigAway sigOwn }
    kind
    tagArea := go.range _ _ spend.tagArea
    tag := spend.tag.moved (go.argument spend.tagArea)
    thirteen := go.range _ _ spend.constants.thirteen
    inputInverse := (go.read spend.constants.thirteen).trans spend.constants.inputInverse
    five := go.range _ _ spend.constants.five
    outputInverse := (go.read spend.constants.five).trans spend.constants.outputInverse
    cacheWrite := by
      rw [execAt, BitVec.add_assoc]
      exact room.own _ _ (by decide)
    idle := spend.idleAt work part
    idleExec := execAt ▸ spend.idleMiss execOwn
    cacheGuard := ⟨both ses.away fun i lt => work.old (ses.guard i lt),
      both ses.slotAway fun i lt => work.old (ses.slotOwned i lt)⟩
    cacheContext := ⟨both (HeldRange.apart spend.table) (use spend.table),
      both (HeldRange.apart spend.slot) (use spend.slot),
      both (HeldRange.apart spend.context) (use spend.context)⟩
    errArea := fun _ => by
      rw [errAt, execAt]
      refine ⟨⟨world.errEven, span_part ses.write (fixed.inside _ own) ses.gap⟩, ?_,
        (ses.away.mono (fixed.inside _ own)).reads, ?_⟩
      · have := errGap blockFit _ blockIn
        rw [← range_eq] at this
        exact this.reads
      · exact (errGap (os := [(552#64, 121)]) (by decide) (C.sp + 552#64, 121)
          (by simp [spots])).symm.reads }

/-- The slots that the check may change: its stack block and the output
cache. -/
def checkSlots : List (Word × Nat) :=
  [(18446744073709502000#64, 49616), (640#64, 32), (672#64, 1)]

/-- The call returns the verdict of the reference. -/
theorem schnorrCall (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem vals [])
    (asked : Asked C P u)
    (sigRead : Span p.readable P.sig P.len.toNat) (sigAway : Apart S (P.sig, P.len.toNat))
    (sigOwn : H.Owned u.mem P.sig P.len.toNat)
    (given : ExecData p.readable CheckSchnorr.block (checkSp C) u.mem P.exec ctx.index
      ctx.tx.body annex none)
    (next : ∀ v, v.pc = programEntry + 1054 → v.regs 2 = C.sp →
      (∀ j ∈ CoreSha.saved, v.regs j = u.regs j) →
      ∀ verdict, verdict = ctx.checkSchnorrSignature annex none (argument u.mem P.sig P.len)
        C.hash →
      v.regs 10 = (if verdict.isOk then 1 else 0) →
      (∀ e, verdict = .error e → readLE v.mem C.err 4 = Core.SchnorrVerdict.number e) →
      H.Quiet ([(C.err, 4)] ++ spots C.sp checkSlots) u.mem v.mem → Served p lib post v) :
    Served p lib post u := by
  have r := request world spend at_ size h asked sigRead sigAway sigOwn given
  obtain ⟨_, trail, -⟩ := h.trail
  have key := world.program.now trail
  refine (CheckSchnorr.checkSchnorrSignature sha cover rep r).bind fun v reply => ?_
  have data := key.data
  rw [size, ← at_.key] at data
  obtain ⟨pc, top, kept, result, stored, -, mem⟩ := reply
  rw [show argument u.mem P.key 32#64 = C.hash from data] at result stored mem
  refine next v (pc.trans asked.link) (top.trans asked.top) kept _ rfl result
    (fun e eq => ?_) (spend.kind.hidden.quiet (mem.parts fun q mem => ?_) fun q mem => ?_)
  · exact at_.err ▸ stored e eq (at_.err ▸ world.errSome)
  · simp only [SchnorrPlaces.spare, List.mem_append] at mem
    rcases mem with (mem | mem | mem) | mem
    · refine ⟨(C.err, 4), by simp, ?_⟩
      unfold Core.SchnorrVerdict.report at mem
      split at mem
      · simp at mem
      · split at mem
        · simp at mem
        · rw [List.mem_singleton.mp mem, at_.err]
          exact .refl
    · refine ⟨q, List.mem_append_left _ (List.mem_append_right _ ?_), .refl⟩
      rw [at_.exec] at mem
      simp only [outputCache, BitVec.add_assoc] at mem
      simp only [spots, checkSlots, List.map_cons]
      exact List.mem_cons_of_mem _ mem
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
    · refine ⟨q, List.mem_append_left _ (List.mem_append_right _ ?_), .refl⟩
      rw [List.mem_singleton.mp mem, range_eq]
      exact List.mem_cons_self
  · refine h.work.owned ⟨S, List.mem_cons_self, ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · rw [List.mem_singleton.mp mem]
      exact world.fixed.inside _ (by simp [ProgramCall.rest])
    · exact world.fixed.stacked (os := checkSlots) (by decide) q mem

end BtcLean.Impl.ISA.RV64.CoreTaproot

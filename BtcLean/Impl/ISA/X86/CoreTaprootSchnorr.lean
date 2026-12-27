import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CheckSchnorrMain
import BtcLean.Impl.ISA.X86.CoreTaprootAsked
import BtcLean.Impl.ISA.X86.CoreTaprootPlaces
import BtcLean.Impl.ISA.X86.CoreTaprootSpending
import BtcLean.Impl.ISA.X86.HasherRoom
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The Schnorr check inside x86-64 VerifyWitnessProgram

  The key path calls CheckSchnorrSignature with the execution data of the
  frame. The proof of CheckSchnorrSignature is reused for the part of the
  shared stack below the frame.

  Checked claims:
  * The arguments and the objects of the spend meet the conditions of the
    callee.
  * The callee returns the verdict of the reference. It changes only the
    status word, its own stack and the output cache.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (SchnorrPlaces SchnorrOperands outputCache)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Held)
open BtcLean.Script (CheckContext)
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.Bip341 (ExecData)
open Core.SecpParse (Faithful)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs back : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)} {u : State}
  {post : State → Prop} {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {annex : Option (List UInt8)}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The stack block of the check. -/
private theorem range_eq :
    (checkSp C + CheckSchnorr.block.1, CheckSchnorr.block.2) =
      (C.sp + 18446744073709502056#64, 49560) := by
  rw [checkSp, BitVec.add_assoc]
  rfl

/-- The call meets the conditions of CheckSchnorrSignature. -/
private theorem request (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem vals [])
    (asked : Asked C fs P.sig P.len back u) (canonical : back.toNat < 2 ^ 47)
    (sigRead : UserSpan p.readable P.sig P.len.toNat) (sigAway : Apart S (P.sig, P.len.toNat))
    (sigOwn : H.Owned u.mem P.sig P.len.toNat)
    (given : ExecData (user p) CheckSchnorr.block (checkSp C) u.mem P.exec ctx.index ctx.tx.body
      annex none) :
    CheckSchnorr.Request p lib (checkSp C) u P ctx input out annex none := by
  have fixed := world.fixed
  have room := fixed.room
  obtain ⟨this, keyAt, execAt, errAt⟩ := at_
  have inner : Part (C.sp + 18446744073709502056#64, 49560) S :=
    fixed.stacked (os := [(18446744073709502056#64, 49560)]) (by decide) _ (by simp [spots])
  have part : Part (checkSp C + CheckSchnorr.block.1, CheckSchnorr.block.2) S := by
    rw [range_eq]
    exact inner
  have go := moves h.work part
  obtain ⟨_, trail, -⟩ := h.trail
  have key := world.program.now trail
  have pushed := asked.pushed
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at pushed
  have at152 : checkSp C + 152#64 = C.sp + 18446744073709551592#64 := by
    rw [checkSp, BitVec.add_assoc]; rfl
  have at160 : checkSp C + 160#64 = C.sp + 18446744073709551600#64 := by
    rw [checkSp, BitVec.add_assoc]; rfl
  have at168 : checkSp C + 168#64 = C.sp + 18446744073709551608#64 := by
    rw [checkSp, BitVec.add_assoc]; rfl
  have cache : outputCache P.exec = spots C.sp [(616#64, 32), (648#64, 1)] := by
    rw [execAt]
    simp only [outputCache, spots, List.map_cons, List.map_nil, BitVec.add_assoc]
    rfl
  have cacheFit : programShape.Fits [(616#64, 32), (648#64, 1)] := by decide
  have cacheClear {a : Word} {n : Nat} (away : Apart S (a, n)) :
      Clear (outputCache P.exec) a n := by
    rw [cache]
    exact Clear.apart (r := (a, n)) fun q mem => away.mono (fixed.stacked cacheFit q mem)
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have errGap {os : List (Word × Nat)} (fit : programShape.Fits os) :
      ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
    (fixed.apart _ own).mono (programShape.slots fit q mem)
  have output : ∀ r ∈ outputCache P.exec, Part r S := fun r mem =>
    fixed.stacked cacheFit r (cache ▸ mem)
  have use {a : Word} {n : Nat} (own : Caller p H S base a n) : H.Owned u.mem a n :=
    fun i lt => h.work.old (Caller.owned own i lt)
  have both {a : Word} {n : Nat} (away : Apart S (a, n)) (own : H.Owned u.mem a n) :
      Clear P.spare a n := fun q mem =>
    (List.mem_append.mp mem).elim (cacheClear away q) (spend.idleMiss own q)
  have execOwn : H.Owned u.mem (C.sp + 528#64) 121 :=
    h.work.owned (r := (C.sp + 528#64, 121)) ⟨S, List.mem_cons_self,
      fixed.stacked (os := [(528#64, 121)]) (by decide) _ (by simp [spots])⟩
  exact {
    pc := asked.pc
    top := asked.top.trans at152.symm
    direction := asked.direction
    texts := by
      have code {b : Word} {image : Array (BitVec 8)} := codeLater (a := b) (code := image)
        fixed.ses.write h.work
      exact ⟨code spend.texts.check, code spend.texts.ctor, code spend.texts.hash,
        code spend.texts.verify, fun k => code (spend.texts.services k)⟩
    room := room.nested _ (by decide) (by decide) (by decide)
    globals := by
      refine ⟨⟨fun k => codeLater fixed.ses.write h.work (spend.secp.code k),
        (go.read spend.slot).trans spend.secp.slot, spend.secp.slotRead, ?_,
        spend.secp.contextRead⟩, (go.range _ _ spend.slot).2, (go.range _ _ spend.context).2,
        asked.tls ▸ fixed.ses.tls, ?_⟩
      · exact fun i lt => (go.at_ spend.context lt).trans (spend.secp.context i lt)
      · rw [asked.tls]
        exact (fixed.ses.away.mono part).reads
    link := by rw [at152, pushed.1]; exact canonical
    thisArg := asked.this.trans this.symm
    sigArg := asked.sigArg
    lenArg := asked.lenArg
    keyArg := asked.keyArg.trans keyAt.symm
    keyLenArg := asked.keyLen
    versionArg := by rw [asked.version]; rfl
    execArg := by rw [at160, pushed.2.1, execAt]
    errArg := by rw [at168, pushed.2.2, errAt]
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
        exact programShape.slots (os := [(18446744073709502056#64, 49560)]) (by decide) _
          (by simp [spots])
      transaction := spend.transaction.move go
      prepared := spend.prepared.move go
      given
      cacheTable := ⟨cacheClear ((Caller.apart spend.checker).mono_right (.head (by decide))),
        cacheClear (Caller.apart spend.verifyEntry)⟩
      cacheSignature := both sigAway sigOwn }
    kind := by
      rw [asked.tls]
      exact spend.classAt fixed.ses.write h.work part fixed.ses.guard rfl rfl rfl output
    tagArea := go.range _ _ spend.tagArea
    tag := spend.tag.moved (go.argument spend.tagArea)
    cacheWrite := by
      rw [execAt, BitVec.add_assoc]
      exact room.store _ _ (by decide)
    idle := spend.idleAt h.work part
    idleExec := execAt ▸ spend.idleMiss execOwn
    cacheGuard := by
      rw [asked.tls]
      exact both fixed.ses.away fun i lt => h.work.old (fixed.ses.guard i lt)
    cacheContext := ⟨both (Caller.apart spend.slot) (use spend.slot),
      both (Caller.apart spend.context) (use spend.context)⟩
    errArea := fun _ => by
      rw [errAt, asked.tls, execAt]
      refine ⟨world.stored, ?_, ((fixed.ses.away.mono (fixed.inside _ own))).reads, ?_⟩
      · have := errGap (os := [(18446744073709502056#64, 49560)]) (by decide)
          (C.sp + 18446744073709502056#64, 49560) (by simp [spots])
        rw [← range_eq] at this
        exact this.reads
      · exact (errGap (os := [(528#64, 121)]) (by decide) (C.sp + 528#64, 121)
          (by simp [spots])).symm.reads }

/-- The call returns the verdict of the reference. -/
theorem schnorrCall (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (at_ : Places C P) (size : C.hash.length = 32)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem vals [])
    (asked : Asked C fs P.sig P.len back u) (canonical : back.toNat < 2 ^ 47)
    (sigRead : UserSpan p.readable P.sig P.len.toNat) (sigAway : Apart S (P.sig, P.len.toNat))
    (sigOwn : H.Owned u.mem P.sig P.len.toNat)
    (given : ExecData (user p) CheckSchnorr.block (checkSp C) u.mem P.exec ctx.index ctx.tx.body
      annex none)
    (next : ∀ v, CallSite (C.sp + 18446744073709551600#64) fs u.regs back v →
      ∀ verdict, verdict = ctx.checkSchnorrSignature annex none (argument u.mem P.sig P.len)
        C.hash →
      (v.regs 0).truncate 8 = (if verdict.isOk then 1#8 else 0#8) →
      (∀ e, verdict = .error e → readLE v.mem C.err 4 = Core.SchnorrVerdict.number e) →
      H.Quiet ([(C.err, 4)] ++ spots C.sp checkSlots) u.mem v.mem → Served p lib post v) :
    Served p lib post u := by
  have r := request world spend at_ size h asked canonical sigRead sigAway sigOwn given
  obtain ⟨_, trail, -⟩ := h.trail
  have key := world.program.now trail
  have pushed := asked.pushed
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at pushed
  refine (CheckSchnorr.checkSchnorrSignature sha cover rep r).bind fun v reply => ?_
  have data := key.data
  rw [size, ← at_.key] at data
  obtain ⟨site, result, stored, -, mem⟩ := reply
  rw [show argument u.mem P.key 32#64 = C.hash from data] at result stored mem
  refine next v ?_ _ rfl result (fun e eq => ?_)
    (spend.kind.hidden.quiet (mem.parts fun q mem => ?_) fun q mem => ?_)
  · have top : u.regs 4 + 8 = C.sp + 18446744073709551600#64 := by
      rw [asked.top, BitVec.add_assoc]; rfl
    rw [top, asked.tls, asked.top, pushed.1] at site
    exact site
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
      rw [List.mem_singleton.mp mem, checkSp, BitVec.add_assoc]
      exact List.mem_cons_self
  · refine h.work.owned ⟨S, List.mem_cons_self, ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · rw [List.mem_singleton.mp mem]
      exact world.fixed.inside _ (by simp [ProgramCall.rest])
    · exact world.fixed.stacked (os := checkSlots) (by decide) q mem

end BtcLean.Impl.ISA.X86.CoreTaproot

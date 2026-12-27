import BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
import BtcLean.Impl.ISA.RV64.CheckSchnorrClose
import BtcLean.Impl.ISA.RV64.SchnorrHashMain
import BtcLean.Impl.ISA.RV64.XOnlyCtor
import BtcLean.Impl.ISA.RV64.XOnlyVerify

/-!
  # The three calls of RV64 CheckSchnorrSignature

  Each callee has its own theorem. The caller's block of the stack
  provides the frame of the callee and the stack below it.

  Checked claims:
  * The local object holds the bytes of the key.
  * The local buffer holds the BIP341 hash if BIP341 defines one.
  * The verifier of either class returns its verdict on the local key and
    hash.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (CheckContext SignatureCache SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Schnorr.verify)
open BtcLean.Serialize
open Core (CacheSeat SchnorrPlaces outputCache)
open Core.Bip341 (ExecData wide)
open Core.SecpParse (Faithful)
open CoreSha (saved)
open Eval.WitnessHash (wipe wipe_changes)
open Hasher (Env Point)
open ShaReply (argument)
open StackBlock (Within Foreign spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell : Word} {s t u : State} {P : SchnorrPlaces}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension} {m : Memory} {g : Nat → Word} {post : State → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The ranges that change before the verification. -/
abbrev before (sp : Word) (P : SchnorrPlaces) : List (Word × Nat) :=
  outputCache P.exec ++ spots sp work

/-- All of them count as changed after the prologue. -/
theorem before_writes (h : Changes (before sp P) m t.mem) : Changes (writes sp P) m t.mem :=
  h.mono fun _ mem => (List.mem_append.mp mem).elim
    (fun mem => List.mem_append_left _ (List.mem_append_left _ mem)) (List.mem_append_right _)

/-- The stack part of the ranges that change after the prologue. -/
theorem early (h : Changes (spots sp work) m t.mem) : Changes (writes sp P) m t.mem :=
  h.mono fun _ mem => List.mem_append_right _ mem

/-- The stack below the frame of a callee is part of the block. -/
private theorem over {rs os : List (Word × Nat)} {d : Word} {a b : Memory}
    (h : Changes (rs ++ spots (sp + d) os) a b)
    (inside : ∀ q ∈ os, ∃ r ∈ work, (d + q.1 - r.1).toNat + q.2 ≤ r.2) :
    Changes (rs ++ spots sp work) a b := by
  intro y gap
  refine h y fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact gap q (List.mem_append_left _ mem)
  · obtain ⟨o, listed, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, own, fits⟩ := inside o listed
    have outside := gap (sp + r.1, r.2) (List.mem_append_right _ (List.mem_map.mpr ⟨r, own, rfl⟩))
    have := StackBlock.outer outside fits
    rwa [StackBlock.rebase r, ← BitVec.add_assoc] at this

/-- The constructor copies the key into the local object. -/
theorem keyed (sha : lib.Covers (CoreSha.library p)) (cover : lib.Covers (XOnly.library p encode))
    (r : Request p lib sp cell s P ctx input out annex ext) (long : Bool)
    (h : Point routine sp (begun s sp cell) (spots sp work) g
      (if long then 138#64 else 260#64) t) (keyAt : t.regs 13 = P.key)
    (next : ∀ u, Point routine sp (begun s sp cell) (spots sp work) (put g 22 (sp + 56#64))
      (if long then 154#64 else 276#64) u →
      argument u.mem (sp + 56#64) 32#64 = argument s.mem P.key 32#64 → Served p lib post u) :
    Served p lib post t := by
  obtain ⟨texts, -, globals, -, -⟩ := r.later (early h.mem)
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2⟩ := keySite long h env keyAt
  have key := r.operands.key
  rw [← mem] at texts globals
  have call : XOnly.CtorRequest p (sp + 18446744073709551536#64) cell 288 u 136#64 P.key := by
    refine ⟨pc, ?_, r.stack.env texts XOnly.ctorRoutine (by simp) (by decide) (by decide),
      ⟨r.stack.even (by decide), ?_, ?_⟩, globals.nested (by decide), ?_, ?_, a1, a2,
      by decide, by decide, key.nested (by decide)⟩
    · rw [top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.read _ _ (by decide)
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.write _ _ (by decide)
    · rw [ra]; cases long <;> decide
    · rw [a0, BitVec.add_assoc]; rfl
  refine .code path ((XOnly.construct sha cover call).bind fun v reply => ?_)
  have delta : Changes (spots sp work) u.mem v.mem :=
    over (rs := []) (os := XOnly.ctorWrites 136#64) reply.mem (by decide)
  have same : argument u.mem P.key 32#64 = argument s.mem P.key 32#64 := by
    have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
    rw [mem]
    exact (h.mem.argument (key.2.clear (by decide))).trans
      (first.argument (key.2.clear (by decide)))
  refine next v ⟨reply.pc.trans ra, reply.top.trans top, fun j at_ =>
    (reply.kept j at_).trans (kept j at_), h.mem.trans (mem ▸ delta)⟩ ?_
  have := reply.stored
  rw [BitVec.add_assoc] at this
  exact this.trans same

/-- The signature hash is computed for the caller's operands. -/
theorem hashed (sha : lib.Covers (CoreSha.library p))
    (r : Request p lib sp cell s P ctx input out annex ext) (long : Bool) {kind : UInt8}
    (h : Point routine sp (begun s sp cell) (spots sp work) g
      (if long then 160#64 else 276#64) t)
    (type_ : wide kind = if long then t.regs 14 else 0)
    (thisAt : g 8 = P.this) (execAt : g 9 = P.exec) (version : g 19 = s.regs 15)
    (next : ∀ u, Point routine sp (begun s sp cell) (before sp P) (put g 23 (sp + 88#64))
      198#64 u →
      u.regs 10 = (if (Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index kind annex
        ext).isSome then 1 else 0) →
      (∀ x, Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index kind annex ext = some x →
        argument u.mem (sp + 88#64) 32#64 = x.bytes) →
      argument u.mem (sp + 56#64) 32#64 = argument t.mem (sp + 56#64) 32#64 →
      ExecData p.readable block sp u.mem P.exec ctx.index ctx.tx.body annex ext →
      Served p lib post u) :
    Served p lib post t := by
  have ops := r.operands
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have ops1 := (ops.after first (by decide)).after h.mem (by decide)
  obtain ⟨texts, -, -, -, -⟩ := r.later (early h.mem)
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2, a3, a4, a5, a6⟩ := hashSite long h env
    thisAt execAt ops.checkerEven ops.checker.1
    (ops.checker.2.clear (os := [(88#64, 32)]) (by decide) (sp + 88#64, 32) (by simp [spots]))
    ops1.body ops1.data ops.present
  have cleared : Changes (spots sp [(88#64, 32)]) t.mem u.mem :=
    mem ▸ wipe_changes (z := (88#64, 32)) (by decide) t.mem
  have fresh : Changes (spots sp work) t.mem u.mem := by
    exact spots_cover cleared (by decide)
  have h2 := h.mem.trans fresh
  obtain ⟨texts2, -, globals2, -, -⟩ := r.later (early h2)
  have ops2 := ops1.after fresh (by decide)
  have total : Changes (spots sp [block]) s.mem u.mem :=
    (spots_cover first (by decide)).trans (spots_cover h2 (by decide))
  have fit : StackBlock.Nested block SchnorrHash.routine.zone 18446744073709551168#64 := by decide
  have whole : Within block [block] := by decide
  have dest : DisjointRead (sp + 88#64) 32 P.exec 121 :=
    ops.given.area.2.clear (os := [(88#64, 32)]) (by decide) (sp + 88#64, 32) (by simp [spots])
  have call : SchnorrHash.Request p (sp + 18446744073709551168#64) cell u (sp + 88#64) P.exec
      P.tx P.row P.data P.coin P.script ctx.index ctx.tx.body input ctx.spentOutputs out kind
      annex ext := by
    refine {
      pc := pc
      top := ?_
      env := r.stack.env texts2 SchnorrHash.routine (by simp) fit (by decide)
      link := by rw [ra]; decide
      destArg := a0
      execArg := a1
      txArg := a2
      indexArg := a3.trans ops1.index
      typeArg := a4.trans type_.symm
      versionArg := a5.trans (version.trans r.versionArg)
      cacheArg := a6
      operands := ops2.transaction.nested fit
      prepared := ops2.prepared.nested fit
      given := ops2.given.around (ops2.given.area.nested fit)
      tagArea := r.tagArea.nested fit
      tag := r.tag.changes total (r.tagArea.2.clear whole)
      thirteen := r.thirteen.nested fit
      inputInverse := (r.thirteen.keep total whole).trans r.inputInverse
      five := r.five.nested fit
      outputInverse := (r.five.keep total whole).trans r.outputInverse
      got := r.globals.got.nested fit
      gotEntry := globals2.gotEntry
      guard := r.globals.guard.nested fit
      round := r.globals.round
      write := Stack.part r.stack.write _ _ (by decide)
      dest := ⟨Stack.part r.stack.read _ _ (by decide), ?_⟩
      cacheWrite := r.cacheWrite
      apart := ⟨r.globals.guard.2.clear (os := [(88#64, 32)]) (by decide) (sp + 88#64, 32)
        (by simp [spots]), dest⟩
      cacheApart := ⟨r.cacheGuard.1 (P.exec + 88#64, 32) (by simp [SchnorrPlaces.spare,
        outputCache]), r.cacheGuard.1 (P.exec + 120#64, 1) (by simp [SchnorrPlaces.spare,
        outputCache])⟩ }
    · rw [top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    · unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets sp (by decide)
  refine .code path (((SchnorrHash.signatureHashSchnorr call).widen sha).bind fun v reply => ?_)
  have delta : Changes (outputCache P.exec ++ spots (sp + 18446744073709551168#64)
      [(536#64, 32), (Eval.WitnessHash.below.1, 4544)]) u.mem v.mem := by
    refine reply.mem.mono fun q mem => ?_
    have same : sp + 18446744073709551168#64 + 536#64 = sp + 88#64 := by
      rw [BitVec.add_assoc]; rfl
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (by dsimp only; rw [same])))
      · exact List.mem_append_left _ mem
    · rw [List.mem_singleton.mp mem]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have keyKept : argument v.mem (sp + 56#64) 32#64 = argument t.mem (sp + 56#64) 32#64 := by
    refine (delta.argument fun q mem => ?_).trans
      (cleared.argument (clearSpot sp (56#64) 32 (by decide)))
    rcases List.mem_append.mp mem with mem | mem
    · exact r.cacheSlot (56#64) 32 (by decide) q (List.mem_append_left _ mem)
    · simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 32) (count := 32) sp (by decide)
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 4544) (count := 32) sp (by decide)
  refine next v ⟨reply.pc.trans ra, reply.top.trans top, fun j at_ =>
    (reply.kept j at_).trans (kept j at_),
      (h2.mono fun _ => List.mem_append_right _).trans (over delta (by decide))⟩
    reply.result reply.stored keyKept (reply.given.around r.operands.given.area)

/-- What holds when the signature hash is known. -/
structure Ready (p : Permissions) (lib : Library) (sp cell : Word) (s t : State)
    (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn) (out : TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) (g : Nat → Word) : Prop where
  /-- The call. -/
  r : Request p lib sp cell s P ctx input out annex ext
  /-- The function has the signature hash. -/
  h : Point routine sp (begun s sp cell) (before sp P) g 198#64 t
  /-- The hash is defined. -/
  one : t.regs 10 = 1
  /-- The live registers for the return. -/
  live : Holds g s P cell
  /-- S0 is the checker. -/
  thisAt : g 8 = P.this
  /-- S4 is the signature. -/
  sigAt : g 20 = P.sig
  /-- S6 is the copy of the key. -/
  keyAt : g 22 = sp + 56#64
  /-- S7 is the hash. -/
  hash : g 23 = sp + 88#64
  /-- The signature has at least 64 bytes. -/
  long : 64 ≤ P.len.toNat
  /-- The execution data. -/
  given : ExecData p.readable block sp t.mem P.exec ctx.index ctx.tx.body annex ext

/-- A caller range misses the changes before the verification. -/
private theorem before_clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
    (apart : Clear (outputCache P.exec) a n) : Clear (before sp P) a n := fun q mem =>
  (List.mem_append.mp mem).elim (apart q) (away.clear (os := work) (by decide) q)

/-- The first word of the checker names its virtual table. -/
private theorem Ready.head (y : Ready p lib sp cell s t P ctx input out annex ext g) :
    readLE t.mem P.this 8 = P.table := by
  have ops := y.r.operands
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  exact (y.h.mem.read (before_clear (ops.checker.head 8 (by decide)).2 ops.cacheTable.1)).trans
    (((ops.checker.head 8 (by decide)).keep first (by decide)).trans ops.first)

/-- The entry of the table is the one at the call. -/
private theorem Ready.entry (y : Ready p lib sp cell s t P ctx input out annex ext g) :
    readLE t.mem (P.table + 56#64) 8 = readLE s.mem (P.table + 56#64) 8 := by
  have ops := y.r.operands
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  exact (y.h.mem.read (before_clear ops.entry.2 ops.cacheTable.2)).trans
    (ops.entry.keep first (by decide))

/-- The signature is the one at the call. -/
private theorem Ready.sig (y : Ready p lib sp cell s t P ctx input out annex ext g) :
    argument t.mem P.sig 64#64 = argument s.mem P.sig 64#64 := by
  have ops := y.r.operands
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have area := ops.signature.head 64 y.long
  have part : Clear (outputCache P.exec) P.sig 64 := fun q mem => by
    have := ops.cacheSignature.field 0 64 (by have := y.long; omega)
    simpa using this q (List.mem_append_left _ mem)
  exact (y.h.mem.argument (before_clear area.2 part)).trans
    (first.argument (area.2.clear (by decide)))

/-- The verdict of the verifier is returned. -/
private theorem Ready.finish {ok : Bool}
    (y : Ready p lib sp cell s t P ctx input out annex ext g)
    (pt : Point routine sp (begun s sp cell) (writes sp P) g 230#64 u)
    (res : u.regs 10 = if ok then 1 else 0)
    (after : ExecData p.readable block sp u.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext (if ok then .ok () else .error .schnorrSig)) u := by
  cases ok with
  | true => exact accepted y.r y.live pt res after
  | false => exact refused y.r y.live pt (by simp) (by simp) (fun _ => res) rfl after

/-- A slot of the frame outside the stack of a callee. -/
private theorem Ready.slot {z : Word × Nat} {d : Word} {n : Nat}
    (y : Ready p lib sp cell s t P ctx input out annex ext g) (o : Word)
    (one : (o - block.1).toNat + n ≤ block.2)
    (two : ∀ i : Fin n, z.2 ≤ (o + BitVec.ofNat 64 i.val - (d + z.1)).toNat) :
    Foreign p.readable z (sp + d) (sp + o) n := by
  refine ⟨Stack.part y.r.stack.read _ _ one, ?_⟩
  unfold StackBlock.Away
  rw [BitVec.add_assoc]
  exact DisjointRead.atOffsets sp two

/-- The generic class calls the method of the key. -/
private theorem generic (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (y : Ready p lib sp cell s t P ctx input out annex ext g)
    (method : readLE s.mem (P.table + 56#64) 8 = coreRV64VerifySchnorrSignatureBase) :
    Served p lib (Reply p sp s P ctx annex ext
      (if Schnorr.verify (argument t.mem (sp + 56#64) 32#64) (argument t.mem (sp + 88#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  have ops := y.r.operands
  have r := y.r
  obtain ⟨texts, -, globals, -, -⟩ := r.later (before_writes y.h.mem)
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  have sigArea := ops.signature.head 64 y.long
  have sigSame := y.sig
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2, a3⟩ := verifySite y.h env y.one y.thisAt
    y.sigAt y.keyAt y.hash ops.checkerEven (ops.checker.head 8 (by decide)).1 y.head
    ⟨ops.entryEven, ops.entry.1⟩ (y.entry.trans method)
  have fit : StackBlock.Nested block XOnly.verifyZone 18446744073709551472#64 := by decide
  rw [← mem] at texts globals sigSame
  have call : XOnly.VerifyRequest p (sp + 18446744073709551472#64) cell u (sp + 56#64)
      (sp + 88#64) P.sig := by
    refine {
      pc := pc
      top := ?_
      env := r.stack.env texts XOnly.verifyRoutine (by simp) (by decide) (by decide)
      room := ⟨r.stack.even (by decide), ?_, ?_⟩
      globals := globals.nested fit
      link := by rw [ra]; decide
      keyArg := a0
      msgArg := a1
      sigArg := a2
      lenArg := a3
      keyArea := y.slot _ (by decide) (by decide)
      msgArea := y.slot _ (by decide) (by decide)
      sigArea := sigArea.nested fit }
    · rw [top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.read _ _ (by decide)
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.write _ _ (by decide)
  refine .code path ((XOnly.verifySchnorr cover rep call).bind fun v reply => ?_)
  rw [sigSame, mem] at reply
  have delta : Changes (spots sp work) t.mem v.mem :=
    mem ▸ over (rs := []) (os := [(XOnly.low.1, XOnly.low.2 + 144)]) reply.mem (by decide)
  exact y.finish ⟨reply.pc.trans ra, reply.top.trans top, fun j at_ =>
      (reply.kept j at_).trans (kept j at_), (before_writes y.h.mem).trans (early delta)⟩
    reply.result (y.given.after delta (by decide))

/-- The caching class calls its verifier. The verifier may change the ranges in
`seat.idle`. -/
private theorem Ready.asked {seat : CacheSeat} {cache : SignatureCache}
    (y : Ready p lib sp cell s t P ctx input out annex ext g) (quiet : P.idle = seat.idle)
    (method : readLE s.mem (P.table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase)
    (c : Refers p sp cell s.mem P seat cache)
    (next : ∀ u, u.mem = t.mem →
      CacheVerifySchnorr.Request p (sp + 18446744073709551504#64) cell u seat cache P.this P.sig
        (sp + 56#64) (sp + 88#64) (argument t.mem (sp + 88#64) 32#64)
        (argument t.mem (sp + 56#64) 32#64) (argument s.mem P.sig 64#64) →
      CacheVerifySchnorr.Below p (sp + 18446744073709551504#64) cell u.mem seat.idle P.this P.sig
        (sp + 56#64) (sp + 88#64) →
      (∀ {ok : Bool} {v : State}, CacheVerifySchnorr.Answer (sp + 18446744073709551504#64) u
        seat.idle ok v → Served p lib (Reply p sp s P ctx annex ext
          (if ok then .ok () else .error .schnorrSig)) v) →
      Served p lib post u) : Served p lib post t := by
  have ops := y.r.operands
  have r := y.r
  obtain ⟨texts, -, globals, -, -⟩ := r.later (before_writes y.h.mem)
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have sigArea := ops.signature.head 64 y.long
  have dataAt : readLE t.mem (sp + 16#64) 8 = P.sig := by
    refine (y.h.mem.read fun q mem => ?_).trans ?_
    · rcases List.mem_append.mp mem with mem | mem
      · exact r.cacheSlot 16#64 8 (by decide) q (List.mem_append_left _ mem)
      · exact clearSpot sp 16#64 8 (by decide) q mem
    · refine Eq.trans ?_ r.sigArg
      simp (disch := decide) only [framed, DisjointRead.read_field, Scan.read_eight]
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2, a3, a4⟩ := cachedSite y.h env y.one
    y.thisAt y.keyAt y.hash dataAt ops.checkerEven (ops.checker.head 8 (by decide)).1 y.head
    ⟨ops.entryEven, ops.entry.1⟩ (y.entry.trans method)
  have total : Changes (writes sp P) (begun s sp cell) t.mem := before_writes y.h.mem
  have linked (k : CacheCode) : BtcLean.Impl.Btcd.RiscV.Text.Mapped k.base k.code t.mem ∧
      TextAccess p k.base k.code.size := by
    have apart {rs : List (Word × Nat)} (own : ∀ q ∈ rs, Span p.writable q.1 q.2) :
        Clear rs k.base k.code.size := fun q mem =>
      Eval.WitnessHash.codeAway (own q mem) (c.linked k).2.2
    exact ⟨total.mapped (apart r.owned)
      (first.mapped (apart (r.own (by decide))) (c.linked k).1), (c.linked k).2⟩
  have held : CacheVerify.Refers p block sp cell P.this seat cache t.mem :=
    (c.held.after first (by decide)).changes y.h.mem
      (before_clear c.held.object.2 c.outputObject)
      (before_clear c.held.contexts.2 c.outputContexts)
  rw [← mem] at texts globals linked held
  have sigSame := y.sig
  rw [← mem] at sigSame
  have size : (argument s.mem P.sig 64#64).length = 64 := by simp [argument]
  have spare {a : Word} {n : Nat} (gap : Clear P.spare a n) : Clear seat.idle a n := fun q mem =>
    gap q (List.mem_append_right _ (quiet ▸ mem))
  have request : CacheVerifySchnorr.Request p (sp + 18446744073709551504#64) cell u seat cache
      P.this P.sig (sp + 56#64) (sp + 88#64) (argument t.mem (sp + 88#64) 32#64)
      (argument t.mem (sp + 56#64) 32#64) (argument s.mem P.sig 64#64) := {
    pc := pc
    top := by rw [top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    texts := ⟨linked .schnorr, linked .schnorrEntry, fun k => linked (.service k), linked .get⟩
    stack := by
      refine ⟨r.stack.even (by decide), ?_, ?_⟩
      · rw [BitVec.add_assoc]; exact Stack.part r.stack.read _ _ (by decide)
      · rw [BitVec.add_assoc]; exact Stack.part r.stack.write _ _ (by decide)
    link := by rw [ra]; decide
    thisArg := a0
    sigArg := a1
    lenArg := by rw [a2, size]; rfl
    keyArg := a3
    hashArg := a4
    got := globals.got.nested (by decide)
    gotEntry := globals.gotEntry
    guard := globals.guard.nested (by decide)
    round := globals.round
    held := held.nested (by decide)
    hashArea := y.slot _ (by decide) (by decide)
    hashBytes := by rw [mem]
    short := by rw [size]; decide
    sigArea := by rw [size]; exact sigArea.nested (by decide)
    sigBytes := by rw [size]; exact sigSame
    keyArea := y.slot _ (by decide) (by decide)
    keyBytes := by rw [mem] }
  have below : CacheVerifySchnorr.Below p (sp + 18446744073709551504#64) cell u.mem seat.idle
      P.this P.sig (sp + 56#64) (sp + 88#64) := {
    read := by rw [BitVec.add_assoc]; exact Stack.part r.stack.read _ _ (by decide)
    write := by rw [BitVec.add_assoc]; exact Stack.part r.stack.write _ _ (by decide)
    texts := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨linked .schnorrBase, texts.routines XOnly.verifyRoutine (by simp)⟩
    globals := globals.nested (by decide)
    object := held.object.nested (by decide)
    keyArea := y.slot _ (by decide) (by decide)
    hashArea := y.slot _ (by decide) (by decide)
    sigArea := sigArea.nested (by decide)
    idleContext := ⟨spare r.cacheContext.got, spare r.cacheContext.slot,
      spare r.cacheContext.context⟩
    idleGot := spare r.cacheGuard.2
    idleKey := spare (r.cacheSlot 56#64 32 (by decide))
    idleHash := spare (r.cacheSlot 88#64 32 (by decide))
    idleSig := by
      have := ops.cacheSignature.field 0 64 (by have := y.long; omega)
      exact spare (by simpa using this) }
  refine .code path (next u mem request below fun {ok v} answer => ?_)
  have low : Changes (spots sp work ++ P.idle) t.mem v.mem := by
    have := answer.mem
    rw [mem] at this
    refine this.mono fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · refine List.mem_append_left _ ?_
      obtain rfl : q = (sp + 18446744073709551504#64 + CacheVerifySchnorr.deep.1,
        CacheVerifySchnorr.deep.2) := List.mem_singleton.mp mem
      rw [BitVec.add_assoc]
      exact List.mem_cons_self
    · exact List.mem_append_right _ (quiet ▸ mem)
  have delta : Changes (writes sp P) t.mem v.mem := low.mono fun q mem =>
    (List.mem_append.mp mem).elim (List.mem_append_right _)
      fun mem => List.mem_append_left _ (List.mem_append_right _ mem)
  have pt : Point routine sp (begun s sp cell) (writes sp P) g 358#64 v := by
    refine ⟨answer.site.pc.trans ra, ?_, fun j at_ => (answer.site.kept j at_).trans (kept j at_),
      total.trans delta⟩
    rw [answer.site.top, BitVec.add_assoc]
    exact BitVec.add_zero sp
  have given : ExecData p.readable block sp v.mem P.exec ctx.index ctx.tx.body annex ext :=
    y.given.keep low fun q mem => (List.mem_append.mp mem).elim
      (y.given.area.2.clear (os := work) (by decide) q) (r.idleExec q)
  obtain ⟨texts', -, -, -, -⟩ := r.later pt.mem
  have env' : Env routine p sp v.mem := by
    simpa using r.stack.env (d := 0) texts' routine (by simp) (by decide) (by decide)
  obtain ⟨w, more, qt, wmem, same⟩ := joinSite pt env'
  exact .code more (y.finish qt (same.trans answer.result) (wmem ▸ given))

/-- The caching class accepts a signature that its cache has and verifies every
other signature. -/
private theorem caching {seat : CacheSeat} {cache : SignatureCache}
    (sha : lib.Covers (CoreSha.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (y : Ready p lib sp cell s t P ctx input out annex ext g)
    (quiet : P.idle = seat.idle)
    (method : readLE s.mem (P.table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase)
    (c : Cached p lib sp cell s.mem P seat cache) :
    Served p lib (Reply p sp s P ctx annex ext
      (if cache.known (cache.schnorrEntry (argument t.mem (sp + 88#64) 32#64)
          (argument t.mem (sp + 56#64) 32#64) (argument s.mem P.sig 64#64)) ||
        Schnorr.verify (argument t.mem (sp + 56#64) 32#64) (argument t.mem (sp + 88#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  refine y.asked quiet method c.refers fun u mem request below back => ?_
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have held : CacheVerify.Held p block sp cell P.this seat cache u.mem :=
    mem ▸ (c.held.after first (by decide)).changes y.h.mem
      (before_clear c.held.object.2 c.refers.outputObject)
      (before_clear c.held.contexts.2 c.refers.outputContexts)
      fun q own => before_clear (c.held.table q own) (c.outputTable q own)
  exact (CacheVerifySchnorr.verifySchnorr sha c.lookup cover rep request
    (held.nested (by decide)) below (by simp [argument])).bind fun v answer => back answer

/-- The caching class gives the verdict of BIP340 if its verifier does. The
caller does not see the entries of the cache. -/
private theorem answered {place : Word} {cache : SignatureCache}
    (cover : lib.Covers (CacheVerifySchnorr.schnorrAnswers p place cache))
    (y : Ready p lib sp cell s t P ctx input out annex ext g) (quiet : P.idle = [])
    (method : readLE s.mem (P.table + 56#64) 8 = coreRV64CachingVerifySchnorrSignatureBase)
    (c : Refers p sp cell s.mem P (.salts place) cache) :
    Served p lib (Reply p sp s P ctx annex ext
      (if Schnorr.verify (argument t.mem (sp + 56#64) 32#64) (argument t.mem (sp + 88#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  refine y.asked quiet method c fun u mem request below back => ?_
  have size : (argument s.mem P.sig 64#64).length = 64 := by simp [argument]
  refine .cover cover ⟨_, _, _, _, _, _, _, _, _, request, below, size⟩ fun v answer => back ?_
  have same : u.regs 2 - 112#64 = sp + 18446744073709551504#64 := by
    rw [request.top, BitVec.add_sub_cancel]
  rw [← request.verdict size, ← same]
  exact answer

/-- The verifier gives the verdict on the signature. -/
theorem judged (sha : lib.Covers (CoreSha.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (y : Ready p lib sp cell s t P ctx input out annex ext g) :
    Served p lib (Reply p sp s P ctx annex ext
      (if ctx.knowsSchnorr (argument t.mem (sp + 88#64) 32#64) (argument t.mem (sp + 56#64) 32#64)
          (argument s.mem P.sig 64#64) ||
        Schnorr.verify (argument t.mem (sp + 56#64) 32#64) (argument t.mem (sp + 88#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  cases y.r.kind with
  | generic none method =>
    rw [CheckContext.knowsSchnorr_plain none, Bool.false_or]
    exact generic cover rep y method
  | caching cache seat some quiet method cached =>
    simp only [CheckContext.knowsSchnorr, some]
    exact caching sha cover rep y quiet method cached
  | answered place cache none quiet method given refers =>
    rw [CheckContext.knowsSchnorr_plain none, Bool.false_or]
    exact answered given y quiet method refers

end BtcLean.Impl.ISA.RV64.CheckSchnorr

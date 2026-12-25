import BtcLean.Impl.ISA.Core.Bip341.Rezone
import BtcLean.Impl.ISA.X86.CheckSchnorrClose
import BtcLean.Impl.ISA.X86.SchnorrHashMain
import BtcLean.Impl.ISA.X86.XOnlyVerify

/-!
  # The three calls of x86-64 CheckSchnorrSignature

  Each callee has its own theorem. The caller's block of the stack
  provides the frame of the callee and the stack below it.

  Checked claims:
  * The local object holds the bytes of the key.
  * The local buffer holds the BIP341 hash if BIP341 defines one.
  * The verifier returns the BIP340 verdict on the local key and hash.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SpendContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Schnorr.verify)
open BtcLean.Serialize
open Core (SchnorrPlaces outputCache)
open Core.Bip341 (ExecData)
open Core.SecpParse (Faithful)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Within Foreign Nested spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp top : Word} {s t : State} {P : SchnorrPlaces}
  {ctx : SpendContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension} {m : Memory} {g : Nat → Word} {post : State → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The part of the block that changes after the prologue. -/
abbrev work : List (Word × Nat) := [(block.1, 49352)]

/-- The stack part of the ranges that change. -/
private theorem wide {a b : Memory} (h : Changes (spots sp work) a b) :
    Changes (writes sp P) a b := by
  have : Changes (spots sp [owned]) a b := spots_cover h (by decide)
  exact this.mono fun _ mem => List.mem_append_right _ mem

/-- Ranges around a callee's frame are part of the caller's block. -/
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

/-- A step that changes only the work area and the cache leads to a point
again. -/
theorem Request.step (r : Request p sp s P ctx input out annex ext)
    (h : Slots m sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 152#64) 8)) ∧ Changes (writes sp P) s.mem m)
    (keep : Changes (outputCache P.exec ++ spots sp work) m t.mem) {back : Word}
    (site : CallSite top s.fsBase g (here + back) t) : Point sp s P g top back t := by
  refine ⟨site, r.slots h.1 keep, h.2.trans fun y gap => keep y fun q mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact gap q (List.mem_append_left _ mem)
  · obtain rfl := List.mem_singleton.mp mem
    have outside := gap (sp + owned.1, owned.2) (List.mem_append_right _ (by simp [spots]))
    exact (by decide : 49352 ≤ 49424).trans outside

/-- The return link of a call lies in the work area. -/
private theorem linkIn (o : Word) (v : Word) (m : Memory)
    (fit : (o - block.1).toNat + 8 ≤ 49352) :
    Changes (spots sp work) m (storeLE 8 m (sp + o) v) :=
  StackBlock.spotStore (r := (block.1, 49352)) (by simp) fit m v

/-- The constructor copies the key into the local object. -/
theorem keyedCall (cover : lib.Covers (XOnly.library p encode))
    (r : Request p sp s P ctx input out annex ext) (long : Bool)
    (h : Point sp s P g sp (if long then 160 else 368) t) (keyAt : t.regs 1 = P.key)
    (clean : Changes (spots sp [block]) s.mem t.mem)
    (next : ∀ u, Point sp s P (keyed g sp) sp (if long then 181 else 389) u →
      Changes (spots sp [block]) s.mem u.mem →
      argument u.mem (sp + 16#64) 32#64 = argument s.mem P.key 32#64 → Served p lib post u) :
    Served p lib post t := by
  have start := And.intro h.slots h.mem
  obtain ⟨texts, -, -⟩ := r.later h.mem
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨⟨pc, top, kept, tls, df⟩, -, -⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path, call, a7, a6, a2⟩ := keySite (f := f0) (fs := s.fsBase) long texts.check
    r.room top
  have linked : Changes (spots sp work) m0 u.mem := by
    rw [call.mem, linkSlot_eq]
    exact linkIn _ _ _ (by decide)
  have now := start.2.trans (wide linked)
  obtain ⟨texts2, globals2, -⟩ := r.later now
  have pure : Changes (spots sp [block]) s.mem u.mem := clean.trans (spots_cover linked (by decide))
  have key := r.operands.key
  have fit : Nested block (XOnly.zone 32) 18446744073709551584#64 := by decide
  have object {a : Word} {n : Nat} (away : StackBlock.Away block sp a n) :
      DisjointRead (sp + 16#64) 32 a n :=
    away.clear (os := [(16#64, 32)]) (by decide) (sp + 16#64, 32) (by simp [spots])
  have shift : sp + 18446744073709551584#64 + 24#64 = sp - 8 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  have request : XOnly.CtorRequest p (sp + 18446744073709551584#64) u (sp + 16#64) P.key := by
    refine {
      pc := call.pc
      top := call.top.trans shift.symm
      direction := path.direction.trans df
      text := texts2.ctor
      room := callee r.room (by decide) (by decide) (by decide)
      globals := ?_
      link := ?_
      objArg := a7
      srcArg := a6.trans keyAt
      lenArg := a2
      write := r.room.store _ _ (by decide)
      area := ?_
      source := key.nested fit
      apart := object key.2
      guard := ?_
      avoid := ⟨Clear.single (object r.globals.slot), Clear.single (object r.globals.context)⟩ }
    · rw [call.tls]
      exact globals2.nested (by decide)
    · rw [shift, ← call.top, call.link]
      cases long <;> decide
    · unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets sp (by decide)
    · rw [call.tls]
      exact object r.globals.guard.2
  refine .code path ((XOnly.construct cover request).bind fun v reply => ?_)
  have delta : Changes (spots sp work) u.mem v.mem := by
    have : Changes ([] ++ spots (sp + 18446744073709551584#64)
        [(XOnly.low.1, XOnly.low.2 + 24), (48#64, 32)]) u.mem v.mem := by
      refine reply.mem.mono fun q mem => ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [spots]
      · obtain rfl := List.mem_singleton.mp mem
        have : sp + 18446744073709551584#64 + 48#64 = sp + 16#64 := by
          rw [BitVec.add_assoc]; rfl
        simp [spots, this]
    exact over this (by decide)
  have keep := linked.trans delta
  refine next v (r.step start (keep.mono fun _ mem => List.mem_append_right _ mem) ?_)
    (clean.trans (spots_cover keep (by decide))) (reply.copied.trans (pure.argument
      (key.2.clear (by decide))))
  have := reply.site
  rw [call.link, call.top, BitVec.sub_add_cancel, call.tls] at this
  refine ⟨?_, this.top, fun j mem => (this.kept j mem).trans ((call.kept j mem).trans ?_),
    this.tls, this.direction⟩
  · rw [this.pc]
  · unfold keyed
    split
    · rfl
    · exact kept j mem

/-- The signature hash is computed for the caller's operands. -/
theorem hashed (sha : lib.Covers (CoreSha.library p))
    (r : Request p sp s P ctx input out annex ext) {kind : UInt8}
    (h : Point sp s P g sp 195 t) (clean : Changes (spots sp [block]) s.mem t.mem)
    (type_ : (t.regs 8).truncate 8 = kind.toBitVec)
    (thisAt : g 3 = P.this) (execAt : g 13 = P.exec)
    (version : (g 15).truncate 32 = if ext.isSome then 3#32 else 2#32)
    (next : ∀ u, Point sp s P g (sp - 16) 255 u →
      u.regs 0 = (if (Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index kind annex
        ext).isSome then 1 else 0) →
      (∀ x, Script.Sighash.taproot ctx.spentOutputs ctx.tx ctx.index kind annex ext = some x →
        argument u.mem (sp + 48#64) 32#64 = x.bytes) →
      argument u.mem (sp + 16#64) 32#64 = argument t.mem (sp + 16#64) 32#64 →
      readLE u.mem (sp + 8#64) 8 = sp + 48#64 →
      ExecData (user p) block sp u.mem P.exec ctx.index ctx.tx.body annex ext →
      Served p lib post u) :
    Served p lib post t := by
  have ops := r.operands
  have start := And.intro h.slots h.mem
  obtain ⟨texts, -, -⟩ := r.later h.mem
  have whole : Within block [block] := by decide
  have ops1 := ops.after clean whole
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨⟨pc, top, kept, tls, df⟩, -, -⟩ := h
  dsimp only at *
  subst pc tls
  have away : DisjointRead (sp - BitVec.ofNat 64 49272) 49448 P.this 40 := by
    rw [show sp - BitVec.ofNat 64 49272 = sp + block.1 by
      rw [BitVec.sub_eq_add_neg]; exact congrArg (sp + ·) (by decide)]
    exact ops.checker.2
  obtain ⟨-, u, path, heap, call, step, cacheAt, spill, a7, a6, a2, a1, a8, a9⟩ := hashSite
    (f := f0) (fs := s.fsBase) texts.check r.room top ((kept 3 (by decide)).trans thisAt)
    ops.checker.1 away ops1.body ops1.data ops.present
  have low : sp - 16 - 8 = sp + 18446744073709551592#64 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have push : Changes (spots sp [(18446744073709551592#64, 8)]) heap u.mem := by
    rw [call.mem, low]
    exact StackBlock.spotStore (r := (18446744073709551592#64, 8)) (by simp) (by decide) heap _
  have before : Changes (spots sp [(18446744073709551592#64, 40), (48#64, 32)]) m0 u.mem :=
    (spots_cover step (by decide)).trans (spots_cover push (by decide))
  have now := start.2.trans (wide (spots_cover before (by decide)))
  obtain ⟨texts2, globals2, -⟩ := r.later now
  have total : Changes (spots sp [block]) s.mem u.mem :=
    clean.trans (spots_cover before (by decide))
  have ops2 := ops1.after (spots_cover before (by decide : ∀ q ∈
    [((18446744073709551592#64 : Word), 40), (48#64, 32)], ∃ r ∈ [block],
      (q.1 - r.1).toNat + q.2 ≤ r.2)) whole
  have fit : Nested block SchnorrHash.routine.zone 18446744073709551168#64 := by decide
  have buffer {a : Word} {n : Nat} (away : StackBlock.Away block sp a n) :
      DisjointRead (sp + 48#64) 32 a n :=
    away.clear (os := [(48#64, 32)]) (by decide) (sp + 48#64, 32) (by simp [spots])
  have shift : sp + 18446744073709551168#64 + 424#64 = sp - 16 - 8 := by
    rw [low, BitVec.add_assoc]
    rfl
  have arg : sp + 18446744073709551168#64 + 432#64 = sp + 18446744073709551600#64 := by
    rw [BitVec.add_assoc]
    rfl
  have sixteen : sp - 16 = sp + 18446744073709551600#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have linkSlot : sp + 18446744073709551168#64 + 424#64 = sp + 18446744073709551592#64 := by
    rw [shift, low]
  have request : SchnorrHash.Request p (sp + 18446744073709551168#64) u (sp + 48#64) P.exec
      P.tx P.row P.data P.coin P.script ctx.index ctx.tx.body input ctx.spentOutputs out kind
      annex ext := by
    refine {
      pc := call.pc
      top := call.top.trans shift.symm
      env := hashEnv r.room texts2 (by decide) (by decide)
      direction := path.direction.trans df
      stack := ?_
      link := ?_
      guard := ?_
      destArg := a7
      execArg := a6.trans ((kept 13 (by decide)).trans execAt)
      txArg := a2
      indexArg := a1.trans ops1.index
      typeArg := a8.trans type_
      versionArg := a9.trans ((congrArg (·.truncate 32) (kept 15 (by decide))).trans version)
      cacheArg := ?_
      operands := ops2.transaction.nested fit
      prepared := ops2.prepared.nested fit
      given := ops2.given.around (ops2.given.area.nested fit)
      tagArea := r.tagArea.nested fit
      tag := r.tag.changes total (r.tagArea.2.clear whole)
      write := r.room.store _ _ (by decide)
      dest := ⟨r.room.load _ _ (by decide), ?_⟩
      cacheWrite := r.cacheWrite
      apart := ⟨?_, ?_, buffer ops.given.area.2⟩
      hashApart := ⟨?_, ?_⟩
      flagApart := ⟨?_, ?_⟩ }
    · exact r.room.load _ _ (by decide)
    · rw [shift, ← call.top, call.link]; decide
    · rw [call.tls]; exact r.globals.guard.nested fit
    · rw [arg, ← sixteen]
      refine Eq.trans ?_ cacheAt
      rw [sixteen]
      exact push.read (clearSpot sp _ 8 (by decide))
    · unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets sp (by decide)
    · rw [call.tls]; exact buffer r.globals.guard.2
    · rw [linkSlot]; exact DisjointRead.atOffsets sp (by decide)
    · rw [call.tls]; exact r.cacheGuard (P.exec + 88#64, 32) (by simp [outputCache])
    · rw [linkSlot]
      exact r.cacheSlot _ 8 (by decide) (P.exec + 88#64, 32) (by simp [outputCache])
    · rw [call.tls]; exact r.cacheGuard (P.exec + 120#64, 1) (by simp [outputCache])
    · rw [linkSlot]
      exact r.cacheSlot _ 8 (by decide) (P.exec + 120#64, 1) (by simp [outputCache])
  refine .code path (((SchnorrHash.signatureHashSchnorr request).widen sha).bind fun v reply => ?_)
  have delta : Changes (outputCache P.exec ++ spots (sp + 18446744073709551168#64)
      [(496#64, 32), (Eval.WitnessHash.below.1, 4528)]) u.mem v.mem := by
    refine reply.mem.mono fun q mem => ?_
    have same : sp + 18446744073709551168#64 + 496#64 = sp + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (by dsimp only; rw [same])))
      · exact List.mem_append_left _ mem
    · rw [List.mem_singleton.mp mem]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have quiet (o : Word) (n : Nat) (one : Within block [(o, n)])
      (two : ∀ i : Fin n, 32 ≤ (o + BitVec.ofNat 64 i.val - 48#64).toNat)
      (three : ∀ i : Fin n, 4528 ≤ (o + BitVec.ofNat 64 i.val -
        (18446744073709551168#64 + Eval.WitnessHash.below.1)).toNat) :
      Clear (outputCache P.exec ++ spots (sp + 18446744073709551168#64)
        [(496#64, 32), (Eval.WitnessHash.below.1, 4528)]) (sp + o) n := by
    intro q mem
    rcases List.mem_append.mp mem with mem | mem
    · exact r.cacheSlot o n one q mem
    · simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 32) sp two
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 4528) sp three
  have stage : Changes (outputCache P.exec ++ spots sp work) m0 v.mem := by
    have one : Changes (spots sp work) m0 u.mem := spots_cover before (by decide)
    exact (one.mono fun _ mem => List.mem_append_right _ mem).trans (over delta (by decide))
  have site : CallSite (sp - 16) s.fsBase g (here + 255) v :=
    ⟨by rw [reply.pc, call.link], by rw [reply.top, call.top, BitVec.sub_add_cancel],
      fun j mem => (reply.kept j mem).trans ((call.kept j mem).trans (kept j mem)),
      reply.tls.trans call.tls, reply.direction⟩
  refine next v (r.step start stage site) reply.result reply.stored ?_ ?_
    (reply.given.around r.operands.given.area)
  · exact (delta.argument (quiet 16#64 32 (by decide) (by decide) (by decide))).trans
      (before.argument (clearSpot sp 16#64 32 (by decide)))
  · exact (delta.read (quiet 8#64 8 (by decide) (by decide) (by decide))).trans
      ((push.read (clearSpot sp 8#64 8 (by decide))).trans spill)

/-- The method of the key gives the verdict on the signature. -/
theorem judged (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp s P ctx input out annex ext)
    (h : Point sp s P g (sp - 16) 255 t) (one : t.regs 0 = 1)
    (thisAt : g 3 = P.this) (sigAt : g 5 = P.sig) (errAt : g 12 = P.err)
    (keyAt : g 14 = sp + 16#64) (spill : readLE t.mem (sp + 8#64) 8 = sp + 48#64)
    (long : 64 ≤ P.len.toNat)
    (given : ExecData (user p) block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext
      (if Schnorr.verify (argument t.mem (sp + 16#64) 32#64) (argument t.mem (sp + 48#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  have ops := r.operands
  have start := And.intro h.slots h.mem
  obtain ⟨texts, -, -⟩ := r.later h.mem
  have clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
      (apart : Clear (outputCache P.exec) a n) : Clear (writes sp P) a n := fun q mem =>
    (List.mem_append.mp mem).elim (apart q) (away.clear (os := [owned]) (by decide) q)
  have table := (h.mem.read (clear ops.entry.2 ops.cacheTable.2)).trans ops.method
  have head := (h.mem.read (clear (ops.checker.head 8 (by decide)).2 ops.cacheTable.1)).trans
    ops.first
  have sigArea := ops.signature.head 64 long
  have sigClear : Clear (writes sp P) P.sig 64 := by
    refine clear sigArea.2 ?_
    simpa using ops.cacheSignature.field 0 64 (by omega)
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨⟨pc, top, kept, tls, df⟩, -, -⟩ := h
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path, call, a7, a6, a2, a1⟩ := verifySite (f := f0) (fs := s.fsBase) texts.check
    r.room top (by rw [one]; decide) ((kept 3 (by decide)).trans thisAt)
    ((kept 14 (by decide)).trans keyAt) spill (ops.checker.head 8 (by decide)).1 head ops.entry.1
    table
  have linked : Changes (spots sp [(18446744073709551608#64, 8)]) m0 u.mem := by
    rw [call.mem, linkSlot_eq]
    exact StackBlock.spotStore (r := (18446744073709551608#64, 8)) (by simp) (by decide) m0 _
  have now := start.2.trans (wide (spots_cover linked (by decide)))
  obtain ⟨texts2, globals2, -⟩ := r.later now
  have fit : Nested block XOnly.verifyZone 18446744073709551504#64 := by decide
  have shift : sp + 18446744073709551504#64 + 104#64 = sp - 8 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  have area (o : Word) (one : (o + BitVec.ofNat 64 49272).toNat + 32 ≤ 49272 + 152 + 24)
      (two : ∀ i : Fin 32, XOnly.verifyZone.2 ≤
        (o + BitVec.ofNat 64 i.val - (18446744073709551504#64 + XOnly.verifyZone.1)).toNat) :
      Foreign (user p) XOnly.verifyZone (sp + 18446744073709551504#64) (sp + o) 32 := by
    refine ⟨r.room.load _ _ one, ?_⟩
    unfold StackBlock.Away
    rw [BitVec.add_assoc]
    exact DisjointRead.atOffsets sp two
  have request : XOnly.VerifyRequest p (sp + 18446744073709551504#64) u (sp + 16#64)
      (sp + 48#64) P.sig := by
    refine {
      pc := call.pc
      top := call.top.trans shift.symm
      direction := path.direction.trans df
      text := texts2.verify
      room := callee r.room (by decide) (by decide) (by decide)
      globals := ?_
      link := ?_
      keyArg := a7
      msgArg := a6
      sigArg := a2.trans ((kept 5 (by decide)).trans sigAt)
      lenArg := a1
      keyArea := area _ (by decide) (by decide)
      msgArea := area _ (by decide) (by decide)
      sigArea := sigArea.nested fit }
    · rw [call.tls]; exact globals2.nested fit
    · rw [shift, ← call.top, call.link]; decide
  refine .code path ((XOnly.verifySchnorr cover rep request).bind fun v reply => ?_)
  rw [linked.argument (clearSpot sp 16#64 32 (by decide)),
    linked.argument (clearSpot sp 48#64 32 (by decide)), now.argument sigClear] at reply
  have delta : Changes (spots sp work) m0 v.mem := by
    have : Changes ([] ++ spots (sp + 18446744073709551504#64)
        [(XOnly.low.1, XOnly.low.2 + 104)]) u.mem v.mem := reply.mem
    have one : Changes (spots sp work) m0 u.mem := spots_cover linked (by decide)
    exact one.trans (over this (by decide))
  have back := reply.site
  rw [call.link, call.top, BitVec.sub_add_cancel, call.tls] at back
  have pt : Point sp s P g sp 308 v :=
    r.step start (delta.mono fun _ mem => List.mem_append_right _ mem)
      ⟨back.pc, back.top, fun j mem => (back.kept j mem).trans ((call.kept j mem).trans
        (kept j mem)), back.tls, back.direction⟩
  have after : ExecData (user p) block sp v.mem P.exec ctx.index ctx.tx.body annex ext :=
    given.after delta (by decide)
  have res := reply.result
  split at res
  · next ok =>
    rw [ite_eq_left ok]
    exact accepted r pt res after
  · next bad =>
    rw [ite_eq_right bad]
    exact refused r pt errAt (by simp) (fun _ => res) rfl after

end BtcLean.Impl.ISA.X86.CheckSchnorr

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
  * The verifier returns the BIP340 verdict on the local key and hash.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (SpendContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Secp256k1 (Schnorr.verify)
open BtcLean.Serialize
open Core (SchnorrPlaces outputCache)
open Core.Bip341 (ExecData wide)
open Core.SecpParse (Faithful)
open CoreSha (saved)
open Eval.WitnessHash (wipe wipe_changes)
open Hasher (Env Point)
open ShaReply (argument)
open StackBlock (Within Foreign spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell : Word} {s t : State} {P : SchnorrPlaces}
  {ctx : SpendContext} {input : TxIn} {out : TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension} {m : Memory} {g : Nat → Word} {post : State → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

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
    (r : Request p sp cell s P ctx input out annex ext) (long : Bool)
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
    (r : Request p sp cell s P ctx input out annex ext) (long : Bool) {kind : UInt8}
    (h : Point routine sp (begun s sp cell) (spots sp work) g
      (if long then 160#64 else 276#64) t)
    (type_ : wide kind = if long then t.regs 14 else 0)
    (thisAt : g 8 = P.this) (execAt : g 9 = P.exec) (version : g 19 = s.regs 15)
    (next : ∀ u, Point routine sp (begun s sp cell) (writes sp P) (put g 23 (sp + 88#64))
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
      cacheApart := ⟨r.cacheGuard.1 (P.exec + 88#64, 32) (by simp [outputCache]),
        r.cacheGuard.1 (P.exec + 120#64, 1) (by simp [outputCache])⟩ }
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
    · exact r.cacheSlot (56#64) 32 (by decide) q mem
    · simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 32) (count := 32) sp (by decide)
      · rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets (width := 4544) (count := 32) sp (by decide)
  refine next v ⟨reply.pc.trans ra, reply.top.trans top, fun j at_ =>
    (reply.kept j at_).trans (kept j at_), (early h2).trans (over delta (by decide))⟩
    reply.result reply.stored keyKept (reply.given.around r.operands.given.area)

/-- The method of the key gives the verdict on the signature. -/
theorem judged (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp cell s P ctx input out annex ext)
    (h : Point routine sp (begun s sp cell) (writes sp P) g 198#64 t) (one : t.regs 10 = 1)
    (live : Holds g s P cell) (thisAt : g 8 = P.this) (sigAt : g 20 = P.sig)
    (keyAt : g 22 = sp + 56#64) (hash : g 23 = sp + 88#64) (long : 64 ≤ P.len.toNat)
    (given : ExecData p.readable block sp t.mem P.exec ctx.index ctx.tx.body annex ext) :
    Served p lib (Reply p sp s P ctx annex ext
      (if Schnorr.verify (argument t.mem (sp + 56#64) 32#64) (argument t.mem (sp + 88#64) 32#64)
        (argument s.mem P.sig 64#64) then .ok () else .error .schnorrSig)) t := by
  have ops := r.operands
  obtain ⟨texts, -, globals, -, whole⟩ := r.later h.mem
  have env : Env routine p sp t.mem := by
    simpa using r.stack.env (d := 0) texts routine (by simp) (by decide) (by decide)
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
      (apart : Clear (outputCache P.exec) a n) : Clear (writes sp P) a n := fun q mem =>
    (List.mem_append.mp mem).elim (apart q) (away.clear (os := work) (by decide) q)
  have table := (h.mem.read (clear ops.entry.2 ops.cacheTable.2)).trans
    ((ops.entry.keep first (by decide)).trans ops.method)
  have head := (h.mem.read (clear (ops.checker.head 8 (by decide)).2 ops.cacheTable.1)).trans
    (((ops.checker.head 8 (by decide)).keep first (by decide)).trans ops.first)
  have sigArea := ops.signature.head 64 long
  have sigSame : argument t.mem P.sig 64#64 = argument s.mem P.sig 64#64 := by
    have part : Clear (outputCache P.exec) P.sig 64 := by
      simpa using ops.cacheSignature.field 0 64 (by omega)
    exact (h.mem.argument (clear sigArea.2 part)).trans
      (first.argument (sigArea.2.clear (by decide)))
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2, a3⟩ := verifySite h env one thisAt sigAt
    keyAt hash ops.checkerEven (ops.checker.head 8 (by decide)).1 head
    ⟨ops.entryEven, ops.entry.1⟩ table
  have fit : StackBlock.Nested block XOnly.verifyZone 18446744073709551472#64 := by decide
  rw [← mem] at texts globals sigSame
  have call : XOnly.VerifyRequest p (sp + 18446744073709551472#64) cell u (sp + 56#64)
      (sp + 88#64) P.sig := by
    have area (o : Word) (one : (o - block.1).toNat + 32 ≤ block.2)
        (two : ∀ i : Fin 32, XOnly.verifyZone.2 ≤
          (o + BitVec.ofNat 64 i.val - (18446744073709551472#64 + XOnly.verifyZone.1)).toNat) :
        Foreign p.readable XOnly.verifyZone (sp + 18446744073709551472#64) (sp + o) 32 := by
      refine ⟨Stack.part r.stack.read _ _ one, ?_⟩
      unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets sp two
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
      keyArea := area _ (by decide) (by decide)
      msgArea := area _ (by decide) (by decide)
      sigArea := sigArea.nested fit }
    · rw [top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.read _ _ (by decide)
    · rw [BitVec.add_assoc]; exact Stack.part r.stack.write _ _ (by decide)
  refine .code path ((XOnly.verifySchnorr cover rep call).bind fun v reply => ?_)
  rw [sigSame, mem] at reply
  have delta : Changes (spots sp work) t.mem v.mem :=
    mem ▸ over (rs := []) (os := [(XOnly.low.1, XOnly.low.2 + 144)]) reply.mem (by decide)
  have pt : Point routine sp (begun s sp cell) (writes sp P) g 230#64 v :=
    ⟨reply.pc.trans ra, reply.top.trans top, fun j at_ => (reply.kept j at_).trans (kept j at_),
      h.mem.trans (early delta)⟩
  have after : ExecData p.readable block sp v.mem P.exec ctx.index ctx.tx.body annex ext :=
    given.after delta (by decide)
  have res := reply.result
  split at res
  · next ok =>
    rw [ite_eq_left ok]
    exact accepted r live pt res after
  · next bad =>
    rw [ite_eq_right bad]
    exact refused r live pt (by simp) (by simp) (fun _ => res) rfl after

end BtcLean.Impl.ISA.RV64.CheckSchnorr

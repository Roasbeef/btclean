import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrMissed

/-!
  # The caching Schnorr verifier on RV64 up to the base class

  Checked claims:
  * If the cache has the entry of the signature, the function returns true.
  * Otherwise it calls the function of the base class with its own
    arguments.
  * Up to then only the stack block and the marks of the cache change.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheVerify (block block_part Held Stack)
open Core (CacheSeat cacheSalt)
open CoreSpend (Calling CallSite)
open Eval.WitnessHash (aligned_add)
open Hasher
open ShaReply (argument)
open StackBlock (Foreign Within Nested spots clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell this data pub hash : Word} {s : State}
  {seat : CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
  {entry : List UInt8} {post : State → Prop}

/-- The call of the lookup with the entry of the signature. -/
structure Asking (sp cell : Word) (s : State) (seat : CacheSeat) (entry : List UInt8) (this : Word)
    (t : State) : Prop where
  /-- The call with the live registers. -/
  call : Calling sp (live s.regs sp cell) t.mem coreRV64SignatureCacheGetBase (here + 84#64) t
  /-- A0 is the cache. -/
  placeArg : t.regs 10 = seat.place
  /-- A1 addresses the entry. -/
  entryArg : t.regs 11 = sp + 24#64
  /-- A2 asks for the mark if the checker does not store new entries. -/
  eraseArg : t.regs 12 = readLE s.mem (this + 40#64) 1 ^^^ 1
  /-- The entry of the signature. -/
  stored : argument t.mem (sp + 24#64) 32#64 = entry
  /-- The caller's registers and the guard. -/
  kept : Kept t.mem sp (readLE s.mem cell 8) s.regs
  /-- The span of the signature is at the start of the frame. -/
  span : readLE t.mem (sp + 0#64) 8 = s.regs 11 ∧ readLE t.mem (sp + 8#64) 8 = s.regs 12
  /-- Only the stack block changes. -/
  mem : Changes (spots sp [block]) s.mem t.mem

/-- From its entry the function calls the lookup with the entry of the
signature. -/
theorem ask (sha : lib.Covers (CoreSha.library p))
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (next : ∀ t,
      Asking sp cell s seat (cache.schnorrEntry digest key sig) this t → Served p lib post t) :
    Served p lib post s := by
  have start : s = ⟨here, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have env0 : Env routine p sp s.mem := by
    simpa using r.stack.env (d := 0) r.texts.verifier r.texts.services (by decide) (by decide)
  have inner {a : Word} {n : Nat} (h : Foreign p.readable block sp a n) :
      Hasher.Foreign routine p sp a n := by
    have := h.nested (y := routine.zone) (d := 0) (by decide)
    simpa using this
  have held := r.held
  have object := held.object
  have second : Foreign p.readable block sp (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  obtain ⟨u1, path1, call1, a0, a1, a2, a3, a4, a5⟩ := enter env0 r.top (inner r.got) r.gotEntry
    (inner r.guard) r.round (r.thisArg ▸ held.even) (r.thisArg ▸ inner second)
    (r.thisArg ▸ held.place)
  rw [← start] at path1
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have in0 : Within block [(0#64, 112)] := by decide
  have own0 := r.stack.own in0
  have texts1 := r.texts.after done own0
  have held1 := held.after done in0
  rw [← call1.mem] at done texts1 held1
  have keep {a : Word} {n : Nat} (area : Foreign p.readable block sp a n) :
      Clear (spots sp [(0#64, 112)]) a n := area.2.clear in0
  have fit : Nested block CacheSchnorr.routine.zone 18446744073709551456#64 := by decide
  have back : sp + 24#64 = sp + 18446744073709551456#64 + 184#64 := by
    rw [BitVec.add_assoc]; rfl
  have apart {a : Word} {n : Nat} (area : Foreign p.readable block sp a n) :
      DisjointRead (sp + 24#64) 32 a n :=
    area.2.clear (os := [(24#64, 32)]) (by decide) (sp + 24#64, 32) (by simp [spots])
  have request : CacheEntry.Request CacheSchnorr.routine (cacheSalt cache 0x53)
      (seat.place + 104#64) p (sp + 18446744073709551456#64) cell u1 (sp + 24#64) := {
    pc := call1.pc
    top := by rw [call1.top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    env := r.stack.env texts1.entry texts1.services fit (by decide)
    link := by rw [call1.link]; decide
    destArg := a1
    source := (held1.contexts.field 104 104 (by decide)).nested fit
    even := aligned_add held1.round (by decide) (by decide)
    salted := held1.salted.schnorr
    got := r.got.nested fit
    gotEntry := (done.read (keep r.got)).trans r.gotEntry
    guard := r.guard.nested fit
    round := r.round
    write := Stack.part r.stack.write _ _ (by decide)
    dest := ⟨Stack.part r.stack.read _ _ (by decide), by
      unfold StackBlock.Away
      rw [BitVec.add_assoc]
      exact DisjointRead.atOffsets sp (by decide)⟩
    apart := apart r.guard }
  have same {a : Word} {n : Word} (area : Foreign p.readable block sp a n.toNat) :
      argument u1.mem a n = argument s.mem a n := done.argument (keep area)
  have sigLen : (word sig.length).toNat = sig.length := by
    have := r.short
    rw [word, BitVec.toNat_ofNat]; omega
  have operands : CacheSchnorr.Operands p (sp + 18446744073709551456#64) u1 seat.place
      (sp + 24#64) hash data pub digest key sig := {
    placeArg := a0
    even := held1.round
    hashArg := a2.trans r.hashArg
    sigArg := a3.trans r.sigArg
    lenArg := a4.trans r.lenArg
    keyArg := a5.trans r.keyArg
    hashArea := r.hashArea.nested fit
    hashApart := apart r.hashArea
    hashBytes := (same r.hashArea).trans r.hashBytes
    short := r.short
    sigArea := r.sigArea.nested fit
    sigApart := apart r.sigArea
    sigBytes := (same (by rw [sigLen]; exact r.sigArea)).trans r.sigBytes
    keyArea := r.keyArea.nested fit
    keyApart := apart r.keyArea
    keyBytes := (same r.keyArea).trans r.keyBytes }
  refine .code path1
    (((CacheSchnorr.computeEntry request operands).widen sha).bind fun u2 reply => ?_)
  have delta : Changes (spots sp [(18446744073709547360#64, 4256), (24#64, 32)]) u1.mem u2.mem := by
    refine reply.mem.mono fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases mem with rfl | rfl
    · exact .inr rfl
    · left
      rw [BitVec.add_assoc]
      rfl
  have fit2 : Within block [(18446744073709547360#64, 4256), (24#64, 32)] := by decide
  have own2 := r.stack.own fit2
  have texts2 := texts1.after delta own2
  have held2 := held1.after delta fit2
  have env2 : Env routine p sp u2.mem := by
    simpa using r.stack.env (d := 0) texts2.verifier texts2.services (by decide) (by decide)
  have pt2 : Point routine sp u2.mem [] (live s.regs sp cell) 68#64 u2 :=
    ⟨reply.pc.trans call1.link, reply.top.trans call1.top, fun j mem =>
      (reply.kept j mem).trans (call1.kept j mem), .refl⟩
  obtain ⟨u3, path3, call3, b0, b1, b2⟩ := lookupSite pt2 env2 r.thisArg rfl held.even object.1
    held2.place
  have flag : readLE u2.mem (this + 40#64) 1 = readLE s.mem (this + 40#64) 1 := by
    have head := object.head 1 (by decide)
    rw [← call1.mem] at *
    exact (delta.read (head.2.clear fit2)).trans (done.read (keep head))
  have slot (o : Word) {n : Nat}
      (gap : ∀ q ∈ [(18446744073709547360#64, 4256), ((24#64, 32) : Word × Nat)], ∀ i : Fin n,
        q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
      Clear (spots sp [(18446744073709547360#64, 4256), (24#64,
        32)]) (sp + o) n := clearSpot sp o n gap
  have kept0 := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  rw [← call1.mem] at kept0
  have kept2 : Kept u2.mem sp (readLE s.mem cell 8) s.regs := by
    refine kept0.after delta ?_
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide),
      slot _ (by decide), slot _ (by decide), slot _ (by decide), by simp⟩
  have cover {os : List (Word × Nat)} (fit : Within block os) {q : Word × Nat}
      (mem : q ∈ spots sp os) : ∃ r ∈ spots sp [block], Part q r :=
    ⟨(sp + block.1, block.2), by simp [spots], block_part fit mem⟩
  have whole : Changes (spots sp [block]) s.mem u2.mem :=
    (done.parts fun q mem => cover in0 mem).trans (delta.parts fun q mem => cover fit2 mem)
  have span := framed_span s.mem sp (readLE s.mem cell 8) s.regs
  rw [← call1.mem] at span
  exact .code path3 (next u3 {
    call := ⟨call3.pc, rfl, call3.link, call3.top, call3.kept⟩
    placeArg := b0
    entryArg := b1
    eraseArg := b2.trans (by rw [flag])
    stored := by rw [call3.mem]; exact reply.stored
    kept := call3.mem ▸ kept2
    span := by
      rw [call3.mem]
      exact ⟨(delta.read (slot _ (by decide))).trans span.1,
        (delta.read (slot _ (by decide))).trans span.2⟩
    mem := call3.mem ▸ whole })

/-- After the lookup the function returns true or calls the base class. -/
theorem Asking.told {t u : State} (q : Asking sp cell s seat entry this t)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (site : CallSite sp (live s.regs sp cell) (here + 84#64) u)
    (keep : Changes (spots sp [(block.1, 4576)] ++ seat.idle) t.mem u.mem) :
    (u.regs 10 = 1 → ∃ v, CheckedTrace p u v ∧ CallSite (sp + 112#64) s.regs (s.regs 1) v ∧
      v.regs 10 = 1 ∧ v.mem = u.mem ∧ Changes (spots sp [block] ++ seat.idle) s.mem v.mem) ∧
    (u.regs 10 = 0 → ∃ v, CheckedTrace p u v ∧ v.mem = u.mem ∧
      Missed p sp cell s seat entry this data (word sig.length) pub hash v) := by
  have fit : Within block [(block.1, 4576)] := by decide
  have whole : Changes (spots sp [block] ++ seat.idle) s.mem u.mem := by
    refine (q.mem.mono fun x mem => List.mem_append_left _ mem).trans (keep.parts fun x mem => ?_)
    exact (List.mem_append.mp mem).elim
      (fun mem => ⟨(sp + block.1, block.2), by simp [spots], block_part fit mem⟩)
      fun mem => ⟨x, List.mem_append_right _ mem, .refl⟩
  have writes : ∀ q ∈ spots sp [block] ++ seat.idle, Span p.writable q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (r.stack.own (by decide) q) (r.held.idleOwn q)
  have texts := r.texts.after whole writes
  have env : Env routine p sp u.mem := by
    simpa using r.stack.env (d := 0) texts.verifier texts.services (by decide) (by decide)
  have pt : Point routine sp u.mem [] (live s.regs sp cell) 84#64 u :=
    ⟨site.pc, site.top, site.kept, .refl⟩
  have slot (o : Word) {n : Nat} (fit : o.toNat + n ≤ 112) :
      Clear (spots sp [(block.1, 4576)] ++ seat.idle) (sp + o) n := fun x mem =>
    (List.mem_append.mp mem).elim (fun mem => by
      obtain rfl : x = (sp + block.1, 4576) := by simpa [spots] using mem
      have far : Apart (sp + block.1 + (o + 4576#64), n) (sp + block.1, 4576) :=
        .behind (o + 4576#64) (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      rw [show sp + block.1 + (o + 4576#64) = sp + o by
        rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.add_assoc sp]
        exact congrArg (· + o) (BitVec.add_zero sp)] at far
      exact far.symm.reads)
      (r.held.idleSlot o n (by
        intro x mem
        rw [List.mem_singleton.mp mem, BitVec.toNat_sub]
        dsimp only
        simp only [BitVec.toNat_ofNat]
        omega) x)
  have kept : Kept u.mem sp (readLE s.mem cell 8) s.regs := by
    refine q.kept.after keep ?_
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide),
      slot _ (by decide), slot _ (by decide), slot _ (by decide), by simp⟩
  have guard : readLE u.mem cell 8 = readLE s.mem cell 8 := whole.read fun q mem =>
    (List.mem_append.mp mem).elim (r.guard.2.clear (by decide) q) (r.held.idleGuard q)
  refine ⟨fun found => ?_, fun found => ?_⟩
  · obtain ⟨v, path, site, mem, bit⟩ := CacheVerifySchnorr.hit pt env found kept rfl
      ⟨r.round, r.guard.1⟩ guard r.link rest
    exact ⟨v, path, site, bit, mem, mem ▸ whole⟩
  · obtain ⟨v, path, call, c0, c1, c2, c3, c4⟩ := missSite pt env found
      ((keep.read (slot _ (by decide))).trans (q.span.1.trans r.sigArg))
      ((keep.read (slot _ (by decide))).trans (q.span.2.trans r.lenArg))
    refine ⟨v, path, call.mem, ⟨?_, c0.trans r.thisArg, c1, c2, c3.trans r.keyArg,
      c4.trans r.hashArg,
      call.mem ▸ kept,
      call.mem ▸ (keep.argument (len := 32#64) (slot _ (by decide))).trans q.stored,
      call.mem ▸ whole⟩⟩
    exact ⟨call.pc, rfl, call.link, call.top, call.kept⟩

/-- With the contract of the lookup, the function returns true or calls the
base class. -/
theorem probe (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (held : Held p block sp cell this seat cache s.mem)
    (hit : cache.known (cache.schnorrEntry digest key sig) = true →
      ∀ v, CallSite (sp + 112#64) s.regs (s.regs 1) v → v.regs 10 = 1 →
        Changes (spots sp [block] ++ seat.idle) s.mem v.mem → Served p lib post v)
    (miss : cache.known (cache.schnorrEntry digest key sig) = false → ∀ v,
      Missed p sp cell s seat (cache.schnorrEntry digest key sig) this data (word sig.length) pub
        hash v →
        Served p lib post v) : Served p lib post s := by
  refine ask sha r fun t q => ?_
  have fit : Within block [block] := by decide
  have texts := r.texts.after q.mem (r.stack.own fit)
  have low : sp - 4096 = sp + 18446744073709547520#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have ready : (CacheGet.library p seat cache.known).ready t := {
    pc := q.call.pc
    text := texts.lookup
    aligned := by rw [q.call.top]; exact r.stack.aligned
    link := by rw [q.call.link]; decide
    scratch := by
      rw [q.call.top, low]
      exact r.stack.low
    place := q.placeArg
    entry := by
      rw [q.entryArg]
      refine ⟨Stack.part r.stack.read _ _ (by decide), ?_⟩
      unfold CoreSha.Below
      rw [q.call.top, low]
      exact DisjointRead.atOffsets sp (by decide)
    erase := by rw [q.eraseArg, held.store]; rfl
    stored := (held.after q.mem fit).stored }
  refine .cover lookup ready fun u reply => ?_
  obtain ⟨ret, res, delta⟩ := reply
  rw [q.entryArg, q.stored] at res
  rw [q.call.top, low] at delta
  have part : Part (sp + 18446744073709547520#64, 4096) (sp + block.1, 4576) := by
    have := Part.at_ (s := (sp + block.1, 4576)) 480#64 4096
      (by decide : (480#64).toNat + 4096 ≤ 4576)
    rwa [BitVec.add_assoc] at this
  have keep : Changes (spots sp [(block.1, 4576)] ++ seat.idle) t.mem u.mem := by
    refine delta.parts fun x mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(sp + block.1, 4576), by simp [spots], part⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  obtain ⟨one, two⟩ := q.told r (q.call.returned ret) keep
  cases found : cache.known (cache.schnorrEntry digest key sig) with
  | true =>
    rw [found] at res
    obtain ⟨v, path, site, bit, -, mem⟩ := one res
    exact .code path (hit found v site bit mem)
  | false =>
    rw [found] at res
    obtain ⟨v, path, -, missed⟩ := two res
    exact .code path (miss found v missed)

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

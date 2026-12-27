import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaMissed

/-!
  # The caching ECDSA verifier on x86-64 up to the base class

  Checked claims:
  * If the cache has the entry of the signature, the function returns true.
  * Otherwise it calls the function of the base class with its own
    arguments.
  * Up to then only the stack block and the marks of the cache change.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheVerify (block owned owned_part Held)
open Core (CacheSeat cacheSalt)
open Hasher (Env Point user)
open ShaReply (argument)
open StackBlock (Foreign Within Nested spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp this vec data pub hash : Word} {s : State}
  {seat : CacheSeat} {cache : SignatureCache} {digest key sig entry : List UInt8}
  {post : State → Prop}

/-- The call of the lookup with the entry of the signature. -/
structure Asking (sp : Word) (s : State) (seat : CacheSeat) (entry : List UInt8) (this : Word)
    (t : State) : Prop where
  /-- The call with the live registers. -/
  call : ∃ m, Calling sp s.fsBase (live s.regs sp) m coreAMD64SignatureCacheGetBase
    (here + 103#64) t
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- RDI is the cache. -/
  placeArg : t.regs 7 = seat.place
  /-- RSI addresses the entry. -/
  entryArg : t.regs 6 = sp
  /-- RDX asks for the mark if the checker does not store new entries. -/
  eraseArg : t.regs 2 = readLE s.mem (this + 40#64) 1 ^^^ 1
  /-- The entry of the signature. -/
  stored : argument t.mem sp 32#64 = entry
  /-- The caller's registers, the guard and the return link. -/
  kept : Slots t.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
    (readLE s.mem (sp + 88#64) 8))
  /-- Only the stack block changes. -/
  mem : Changes (spots sp [owned 88]) s.mem t.mem

/-- From its entry the function calls the lookup with the entry of the
signature. -/
theorem ask (sha : lib.Covers (CoreSha.library p))
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (next : ∀ t,
      Asking sp s seat (cache.ecdsaEntry digest key sig) this t → Served p lib post t) :
    Served p lib post s := by
  have start : s = ⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have held := r.held
  have object := held.object
  have second : Foreign (user p) (block 88) sp (this + 48#64) 8 := by
    have := object.field 8 8 (by decide)
    rwa [BitVec.add_assoc] at this
  obtain ⟨-, u1, path1, heap, call1, a7, a6, a2, a1, a8, step, slots⟩ :=
    enter (f := s.flags) (fs := s.fsBase) r.texts.verifier r.room r.top r.guard r.thisArg
      second held.place rfl
  rw [← start] at path1
  have df1 := path1.direction.trans r.direction
  have low8 : sp - 8 = sp + 18446744073709551608#64 := Eval.WitnessHash.link_eq sp
  have done : Changes (spots sp [(18446744073709551608#64, 96)]) s.mem u1.mem := by
    rw [call1.mem]
    exact (spots_cover step (by decide)).trans (spots_cover (push _ _) (by decide))
  have in0 : Within (block 88) [(18446744073709551608#64, 96)] := by decide
  have texts1 := r.texts.after done (CacheVerify.own r.room (by decide))
  have held1 := held.after done in0
  have keep {a : Word} {n : Nat} (area : Foreign (user p) (block 88) sp a n) :
      Clear (spots sp [(18446744073709551608#64, 96)]) a n := area.2.clear in0
  have fit : Nested (block 88) CacheEcdsa.routine.zone 18446744073709551472#64 := by decide
  have bare : sp + 0#64 = sp := BitVec.add_zero sp
  have apart {a : Word} {n : Nat} (area : Foreign (user p) (block 88) sp a n) :
      DisjointRead sp 32 a n := by
    have := area.2.clear (os := [(0#64, 32)]) (by decide) (sp + 0#64, 32) (by simp [spots])
    rwa [bare] at this
  have shift : sp + 18446744073709551472#64 + 136#64 = sp - 8 := by
    rw [low8, BitVec.add_assoc]; rfl
  have request : CacheEntry.Request CacheEcdsa.routine (cacheSalt cache 0x45) seat.place p
      (sp + 18446744073709551472#64) u1 sp := {
    pc := call1.pc
    top := call1.top.trans shift.symm
    direction := df1
    texts := ⟨by simpa using texts1.entry, texts1.services⟩
    room := CacheVerify.nested r.room (by decide) (by decide)
    link := by
      change (readLE u1.mem (sp + 18446744073709551472#64 + 136#64) 8).toNat < 2 ^ 47
      rw [shift, ← call1.top, call1.link]; decide
    destArg := a6
    source := (held1.contexts.head 104 (by decide)).nested fit
    salted := held1.salted.ecdsa
    guard := by rw [call1.tls]; exact r.guard.nested fit
    write := r.room.storeTop 32 (by decide)
    dest := ⟨r.room.loadTop 32 (by decide), by
      unfold StackBlock.Away
      have : DisjointRead (sp + (18446744073709551472#64 + CacheEcdsa.routine.zone.1))
        CacheEcdsa.routine.zone.2 (sp + 0#64) 32 := DisjointRead.atOffsets sp (by decide)
      rwa [bare, ← BitVec.add_assoc] at this⟩
    apart := ⟨by rw [call1.tls]; exact apart r.guard, by
      change DisjointRead sp 32 (sp + 18446744073709551472#64 + 136#64) 8
      rw [shift, low8]
      have : DisjointRead (sp + 0#64) 32 (sp + 18446744073709551608#64) 8 :=
        DisjointRead.atOffsets sp (by decide)
      rwa [bare] at this⟩ }
  have same {a : Word} {n : Word} (area : Foreign (user p) (block 88) sp a n.toNat) :
      argument u1.mem a n = argument s.mem a n := done.argument (keep area)
  have keySize := Core.announced_size r.valid
  have keyLen : (word key.length).toNat = key.length := by
    rw [word, BitVec.toNat_ofNat]; omega
  have sigLen : (word sig.length).toNat = sig.length := by
    have := r.short
    rw [word, BitVec.toNat_ofNat]; omega
  have operands : CacheEcdsa.Operands p (sp + 18446744073709551472#64) u1 seat.place sp
      hash vec data pub digest key sig := {
    placeArg := a7
    hashArg := a2.trans r.hashArg
    vecArg := a1.trans r.vecArg
    keyArg := a8.trans r.keyArg
    hashArea := r.hashArea.nested fit
    hashApart := apart r.hashArea
    hashBytes := (same r.hashArea).trans r.hashBytes
    vecArea := r.vecArea.nested fit
    vecApart := apart r.vecArea
    first := (done.read (keep (r.vecArea.head 8 (by decide)))).trans r.first
    last := (done.read (keep (r.vecArea.field 8 8 (by decide)))).trans r.last
    short := r.short
    sigArea := r.sigArea.nested fit
    sigApart := apart r.sigArea
    sigBytes := (same (by rw [sigLen]; exact r.sigArea)).trans r.sigBytes
    valid := r.valid
    keyArea := r.keyArea.nested fit
    keyApart := apart r.keyArea
    keyBytes := (same (by rw [keyLen]; exact r.keyArea)).trans r.keyBytes }
  refine .code path1
    (((CacheEcdsa.computeEntry request operands).widen sha).bind fun u2 reply => ?_)
  have fit2 : Within (owned 88) [((owned 88).1, 4264), (0#64, 32)] := by decide
  have fit3 : Within (block 88) [((owned 88).1, 4264), (0#64, 32)] := by decide
  have delta : Changes (spots sp [((owned 88).1, 4264), (0#64, 32)]) u1.mem u2.mem := by
    have : Changes (spots sp [(0#64, 32), (18446744073709551472#64 + Eval.WitnessHash.below.1,
        4240)]) u1.mem u2.mem := by
      refine reply.mem.mono fun q mem => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases mem with rfl | rfl
      · exact .inl (by rw [bare])
      · exact .inr (by rw [BitVec.add_assoc])
    exact spots_cover this (by decide)
  have texts2 := texts1.after delta (CacheVerify.own r.room fit2)
  have held2 := held1.after delta fit3
  have env2 : Env routine p sp u2.mem := by
    simpa using CacheVerify.env (d := 0) r.room texts2.verifier texts2.services (by decide)
      (by decide)
  have back1 := reply.site
  rw [call1.link, call1.top, BitVec.sub_add_cancel, call1.tls] at back1
  have pt2 : Point routine sp s.fsBase u2.mem [] (live s.regs sp) 81#64 u2 :=
    ⟨back1.pc, back1.top, fun j mem => (back1.kept j mem).trans (call1.kept j mem), back1.tls,
      back1.direction, .refl⟩
  obtain ⟨-, u3, path3, call3, b7, b6, b2⟩ := lookupSite pt2 env2 r.thisArg rfl object.1 held2.place
  have link3 : Changes (spots sp [(18446744073709551608#64, 8)]) u2.mem u3.mem := by
    rw [call3.mem]; exact push _ _
  have head := object.head 1 (by decide)
  have flag : readLE u2.mem (this + 40#64) 1 = readLE s.mem (this + 40#64) 1 :=
    (delta.read (head.2.clear fit3)).trans (done.read (keep head))
  have slot (os : List (Word × Nat)) (gap : ∀ q ∈ os, ∀ i : Fin 56,
      q.2 ≤ (40#64 + BitVec.ofNat 64 i.val - q.1).toNat) : Clear (spots sp os) (sp + 40#64) 56 :=
    clearSpot sp 40#64 56 gap
  have kept1 : Slots u1.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 88#64) 8)) := by
    rw [call1.mem]
    exact slots.changes (push _ _) (slot _ (by decide)) (fields _ _ _)
  have kept3 := (kept1.changes delta (slot _ (by decide)) (fields _ _ _)).changes link3
    (slot _ (by decide)) (fields _ _ _)
  have cover {os : List (Word × Nat)} (fit : Within (owned 88) os) {q : Word × Nat}
      (mem : q ∈ spots sp os) : ∃ r ∈ spots sp [owned 88], Part q r :=
    ⟨(sp + (owned 88).1, (owned 88).2), by simp [spots], owned_part fit mem⟩
  have whole : Changes (spots sp [owned 88]) s.mem u3.mem :=
    ((done.parts fun q mem => cover (by decide) mem).trans
      (delta.parts fun q mem => cover fit2 mem)).trans
      (link3.parts fun q mem => cover (by decide) mem)
  exact .code path3 (next u3 {
    call := ⟨_, call3⟩
    direction := path3.direction.trans back1.direction
    placeArg := b7
    entryArg := b6
    eraseArg := b2.trans (by rw [flag])
    stored := by
      refine Eq.trans ?_ reply.stored
      have := link3.argument (len := 32#64) (clearSpot sp 0#64 32 (by decide))
      rwa [bare] at this
    kept := kept3
    mem := whole })

/-- After the lookup the function returns true or calls the base class. -/
theorem Asking.told {t u : State} (q : Asking sp s seat entry this t)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 103#64) u)
    (keep : Changes (spots sp [((owned 88).1, 4264)] ++ seat.idle) t.mem u.mem) :
    ((u.regs 0).truncate 8 = 1#8 → ∃ v, CheckedTrace p u v ∧
      CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) v ∧
      (v.regs 0).truncate 8 = 1#8 ∧ v.mem = u.mem ∧
      Changes (spots sp [owned 88] ++ seat.idle) s.mem v.mem) ∧
    ((u.regs 0).truncate 8 = 0#8 → ∃ v, CheckedTrace p u v ∧
      Changes (spots sp [((owned 88).1, 4264)]) u.mem v.mem ∧
      Missed p sp s seat entry this vec pub hash v) := by
  have fit : Within (owned 88) [((owned 88).1, 4264)] := by decide
  have whole : Changes (spots sp [owned 88] ++ seat.idle) s.mem u.mem := by
    refine (q.mem.mono fun x mem => List.mem_append_left _ mem).trans (keep.parts fun x mem => ?_)
    exact (List.mem_append.mp mem).elim
      (fun mem => ⟨(sp + (owned 88).1, (owned 88).2), by simp [spots], owned_part fit mem⟩)
      fun mem => ⟨x, List.mem_append_right _ mem, .refl⟩
  have writes : ∀ q ∈ spots sp [owned 88] ++ seat.idle, UserSpan p.writable q.1 q.2 :=
    fun q mem => (List.mem_append.mp mem).elim (CacheVerify.own r.room (by decide) q)
      (r.held.idleOwn q)
  have texts := r.texts.after whole writes
  have env : Env routine p sp u.mem := by
    simpa using CacheVerify.env (d := 0) r.room texts.verifier texts.services (by decide)
      (by decide)
  have pt : Point routine sp s.fsBase u.mem [] (live s.regs sp) 103#64 u :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, .refl⟩
  have below (o : Word) {n : Nat} (gap : ∀ q ∈ [((owned 88).1, 4264)], ∀ i : Fin n,
      q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) (inside : Within (block 88) [(o, n)]) :
      Clear (spots sp [((owned 88).1, 4264)] ++ seat.idle) (sp + o) n := fun x mem =>
    (List.mem_append.mp mem).elim (clearSpot sp o n gap x) (r.held.idleSlot o n inside x)
  have kept := q.kept.changes keep (lo := 40#64) (n := 56) (below _ (by decide) (by decide))
    (fields _ _ _)
  have low := below 0#64 (n := 32) (by decide) (by decide)
  rw [show sp + 0#64 = sp from BitVec.add_zero sp] at low
  have stored := (keep.argument (len := 32#64) low).trans q.stored
  have guard : readLE u.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
    whole.read fun q mem =>
      (List.mem_append.mp mem).elim (r.guard.2.clear (by decide) q) (r.held.idleGuard q)
  refine ⟨fun found => ?_, fun found => ?_⟩
  · obtain ⟨-, v, path, pt5, mem5, bit5⟩ := hitSite pt env found
    obtain ⟨-, x, path6, site6, mem6, bit6⟩ := finish pt5 (mem5 ▸ env) r.room (mem5 ▸ kept)
      r.guard.1 (mem5 ▸ guard) r.link rest
    exact ⟨x, path.trans path6, site6, by rw [bit6, bit5]; rfl, mem6.trans mem5,
      (mem6.trans mem5) ▸ whole⟩
  · obtain ⟨-, v, path, call, c7, c6, c2, c1⟩ := missSite pt env found
    have link : Changes (spots sp [(18446744073709551608#64, 8)]) u.mem v.mem := by
      rw [call.mem]; exact push _ _
    have near : Changes (spots sp [((owned 88).1, 4264)]) u.mem v.mem :=
      spots_cover link (by decide)
    have low := clearSpot (os := [(18446744073709551608#64, 8)]) sp 0#64 32 (by decide)
    rw [show sp + 0#64 = sp from BitVec.add_zero sp] at low
    exact ⟨v, path, near, ⟨_, call⟩, path.direction.trans site.direction,
      c7.trans r.thisArg, c6.trans r.vecArg, c2.trans r.keyArg, c1.trans r.hashArg,
      kept.changes link (lo := 40#64) (n := 56) (clearSpot sp 40#64 56 (by decide))
        (fields _ _ _),
      (link.argument (len := 32#64) low).trans stored,
      whole.trans ((spots_cover link (by decide)).mono fun q mem => List.mem_append_left _ mem)⟩

/-- With the contract of the lookup, the function returns true or calls the
base class. -/
theorem probe (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (held : Held p (block 88) sp (s.fsBase + 40#64) this seat cache s.mem)
    (hit : cache.known (cache.ecdsaEntry digest key sig) = true →
      ∀ v, CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) v →
        (v.regs 0).truncate 8 = 1#8 →
        Changes (spots sp [owned 88] ++ seat.idle) s.mem v.mem → Served p lib post v)
    (miss : cache.known (cache.ecdsaEntry digest key sig) = false → ∀ v,
      Missed p sp s seat (cache.ecdsaEntry digest key sig) this vec pub hash v →
        Served p lib post v) : Served p lib post s := by
  refine ask sha r fun t q => ?_
  have texts := r.texts.after q.mem (CacheVerify.own r.room (by decide))
  have held1 := held.after q.mem (by decide)
  obtain ⟨heap, call⟩ := q.call
  have low8 : sp - 8 = sp + 18446744073709551608#64 := Eval.WitnessHash.link_eq sp
  have bare : sp + 0#64 = sp := BitVec.add_zero sp
  have below : sp - 8 - BitVec.ofNat 64 4096 = sp + 18446744073709547512#64 := by
    rw [low8, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have ready : (CacheGet.library p seat cache.known).ready t := {
    pc := call.pc
    text := texts.lookup
    abi := call.entry q.direction r.room.aligned (by decide)
      (by rw [below]; exact r.room.load _ _ (by decide))
      (by rw [below]; exact r.room.store _ _ (by decide))
    place := q.placeArg
    entry := by
      rw [q.entryArg]
      refine ⟨r.room.loadTop 32 (by decide), ?_⟩
      unfold CoreSha.Below
      rw [call.top]
      have : DisjointRead (sp + 18446744073709547512#64) 4104 (sp + 0#64) 32 :=
        DisjointRead.atOffsets sp (by decide)
      rwa [bare, ← below] at this
    erase := by rw [q.eraseArg, held.store]; rfl
    stored := held1.stored }
  refine .cover lookup ready fun u reply => ?_
  obtain ⟨ret, res, delta⟩ := reply
  rw [q.entryArg, q.stored] at res
  rw [call.top] at delta
  have keep : Changes (spots sp [((owned 88).1, 4264)] ++ seat.idle) t.mem u.mem := by
    refine delta.parts fun x mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨(sp + (owned 88).1, 4264), by simp [spots], ?_⟩
      have := Part.at_ (s := (sp + (owned 88).1, 4264)) 160#64 4096
        (by decide : (160#64).toNat + 4096 ≤ 4264)
      rw [BitVec.add_assoc, (by decide : (owned 88).1 + 160#64 = 18446744073709547512#64),
        ← below] at this
      exact this
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  obtain ⟨one, two⟩ := q.told r (call.returned ret) keep
  cases found : cache.known (cache.ecdsaEntry digest key sig) with
  | true =>
    rw [found] at res
    obtain ⟨v, path, site, bit, -, mem⟩ := one res
    exact .code path (hit found v site bit mem)
  | false =>
    rw [found] at res
    obtain ⟨v, path, -, missed⟩ := two res
    exact .code path (miss found v missed)

end BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

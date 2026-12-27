import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.CacheGet
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaRequest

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
open CacheVerify (block owned owned_part)
open Core (CacheSeat cacheSalt)
open Hasher (Env Point user)
open ShaReply (argument)
open StackBlock (Foreign Within Nested spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp this vec data pub hash : Word} {s : State}
  {seat : CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
  {post : State → Prop}

/-- The ranges that may change up to the call of the base class. -/
abbrev spent (sp : Word) (seat : CacheSeat) : List (Word × Nat) :=
  spots sp [((owned 88).1, 4264), (0#64, 32)] ++ seat.idle

/-- The call of the base class after a miss. -/
structure Missed (p : Permissions) (sp : Word) (s : State) (seat : CacheSeat)
    (this vec pub hash : Word) (v : State) : Prop where
  /-- The call with the live registers. -/
  call : ∃ m, Calling sp s.fsBase (live s.regs sp) m coreAMD64VerifyECDSASignatureBase
    (here + 161#64) v
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- RDI is the checker. -/
  thisArg : v.regs 7 = this
  /-- RSI is the vector of the signature. -/
  vecArg : v.regs 6 = vec
  /-- RDX is the key. -/
  keyArg : v.regs 2 = pub
  /-- RCX is the signature hash. -/
  hashArg : v.regs 1 = hash
  /-- The caller's registers, the guard and the return link. -/
  kept : Slots v.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
    (readLE s.mem (sp + 88#64) 8))
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [owned 88] ++ seat.idle) s.mem v.mem

/-- The base class returns to the function, which returns the same verdict. The
call changed one range below the frame. -/
theorem Missed.back {v w : State} {ok : Bool} {q : Word × Nat}
    (miss : Missed p sp s seat this vec pub hash v)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 161#64) w)
    (bit : (w.regs 0).truncate 8 = if ok then 1#8 else 0#8) (delta : Changes [q] v.mem w.mem)
    (own : UserSpan p.writable q.1 q.2) (frame : Apart q (sp, 96))
    (guard : Apart q (s.fsBase + 40#64, 8)) (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧
      CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) u ∧ u.mem = w.mem ∧
      (u.regs 0).truncate 8 = if ok then 1#8 else 0#8 := by
  have writes : ∀ q ∈ spots sp [owned 88] ++ seat.idle, UserSpan p.writable q.1 q.2 :=
    fun q mem => (List.mem_append.mp mem).elim (CacheVerify.own r.room (by decide) q)
      (r.held.idleOwn q)
  have texts := (r.texts.after miss.mem writes).after delta (by simpa using own)
  have env : Env routine p sp w.mem := by
    simpa using CacheVerify.env (d := 0) r.room texts.verifier texts.services (by decide)
      (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away (block 88) sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [owned 88] ++ seat.idle) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear (by decide) q) (idle q)
  have one : Clear [q] (this + 40#64) 1 := .single (object.mono_right (.head (by decide))).reads
  have two : Clear (spots sp [owned 88] ++ seat.idle) (this + 40#64) 1 :=
    clear (r.held.object.head 1 (by decide)).2
      (by simpa using r.held.idleObject.field 0 1 (by decide))
  have store := (delta.read one).trans ((miss.mem.read two).trans r.held.store)
  have same := (delta.read (.single guard.reads)).trans
    (miss.mem.read (clear r.guard.2 r.held.idleGuard))
  have kept := miss.kept.changes delta (lo := 40#64) (n := 56)
    (.single (frame.mono_right
      (Part.at_ (s := (sp, 96)) 40#64 56 (by decide : (40#64).toNat + 56 ≤ 96))).reads)
    (by simp [saved])
  have pt : Point routine sp s.fsBase w.mem [] (live s.regs sp) 161#64 w :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, .refl⟩
  obtain ⟨-, u, path, pt1, mem1, bit1⟩ := baseSite pt env r.thisArg
    (r.held.object.head 1 (by decide)).1 store bit
  obtain ⟨-, x, path2, site2, mem2, bit2⟩ := finish pt1 (mem1 ▸ env) r.room (mem1 ▸ kept)
    r.guard.1 (mem1 ▸ same) r.link fun j mem no => by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd (by decide) no
  exact ⟨x, path.trans path2, site2, mem2.trans mem1, bit2 ▸ bit1⟩

/-- From its entry the function returns true or calls the base class. -/
theorem probe (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (hit : cache.known (cache.ecdsaEntry digest key sig) = true →
      ∀ v, CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) v →
        (v.regs 0).truncate 8 = 1#8 →
        Changes (spots sp [owned 88] ++ seat.idle) s.mem v.mem → Served p lib post v)
    (miss : cache.known (cache.ecdsaEntry digest key sig) = false →
      ∀ v, Missed p sp s seat this vec pub hash v → Served p lib post v) :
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
  have push (heap : Memory) (back : Word) :
      Changes (spots sp [(18446744073709551608#64, 8)]) heap (storeLE 8 heap (sp - 8) back) := by
    rw [low8]
    exact StackBlock.spotStore (r := (18446744073709551608#64, 8)) (by simp) (by decide) heap _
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
  have pt2 : Point routine sp s.fsBase u1.mem (spent sp seat) (live s.regs sp) 81#64 u2 :=
    ⟨back1.pc, back1.top, fun j mem => (back1.kept j mem).trans (call1.kept j mem), back1.tls,
      back1.direction, delta.mono fun q mem => List.mem_append_left _ mem⟩
  obtain ⟨-, u3, path3, call3, b7, b6, b2⟩ := lookupSite pt2 env2 r.thisArg rfl object.1
    held2.store held2.place
  have link3 : Changes (spots sp [(18446744073709551608#64, 8)]) u2.mem u3.mem := by
    rw [call3.mem]; exact push _ _
  have texts3 := texts2.after link3 (CacheVerify.own r.room (by decide))
  have held3 := held2.after link3 (by decide)
  have below : sp - 8 - BitVec.ofNat 64 4096 = sp + 18446744073709547512#64 := by
    rw [low8, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have ready : (CacheGet.library p seat cache.known).ready u3 := {
    pc := call3.pc
    text := texts3.lookup
    abi := call3.entry (path3.direction.trans back1.direction) r.room.aligned (by decide)
      (by rw [below]; exact r.room.load _ _ (by decide))
      (by rw [below]; exact r.room.store _ _ (by decide))
    place := b7
    entry := by
      rw [b6]
      refine ⟨r.room.loadTop 32 (by decide), ?_⟩
      unfold CoreSha.Below
      rw [call3.top]
      have : DisjointRead (sp + 18446744073709547512#64) 4104 (sp + 0#64) 32 :=
        DisjointRead.atOffsets sp (by decide)
      rwa [bare, ← below] at this
    erase := b2
    stored := held3.stored }
  refine .code path3 (.cover lookup ready fun u4 reply4 => ?_)
  obtain ⟨ret, res, delta4⟩ := reply4
  have stored : argument u3.mem sp 32#64 = cache.ecdsaEntry digest key sig := by
    refine Eq.trans ?_ reply.stored
    have := link3.argument (len := 32#64) (clearSpot sp 0#64 32 (by decide))
    rwa [bare] at this
  rw [b6, stored] at res
  rw [call3.top] at delta4
  have delta4' : Changes (spent sp seat) u2.mem u4.mem := by
    have one : Changes (spent sp seat) u2.mem u3.mem :=
      (spots_cover link3 (by decide)).mono fun q mem => List.mem_append_left _ mem
    refine one.trans (delta4.parts fun q mem => ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨(sp + (owned 88).1, 4264), by simp [spots], ?_⟩
      have := Part.at_ (s := (sp + (owned 88).1, 4264)) 160#64 4096
        (by decide : (160#64).toNat + 4096 ≤ 4264)
      rw [BitVec.add_assoc, (by decide : (owned 88).1 + 160#64 = 18446744073709547512#64),
        ← below] at this
      exact this
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have total := (delta.mono fun q mem => List.mem_append_left seat.idle mem).trans delta4'
  have ownAll : ∀ q ∈ spent sp seat, UserSpan p.writable q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (CacheVerify.own r.room fit2 q) (held.idleOwn q)
  have texts4 := texts1.after total ownAll
  have env4 : Env routine p sp u4.mem := by
    simpa using CacheVerify.env (d := 0) r.room texts4.verifier texts4.services (by decide)
      (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away (block 88) sp a n)
      (idle : Clear seat.idle a n) : Clear (spent sp seat) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear fit3 q) (idle q)
  have site := call3.returned ret
  have pt4 : Point routine sp s.fsBase u1.mem (spent sp seat) (live s.regs sp) 103#64 u4 :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, total⟩
  have fields : ∀ v ∈ saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 88#64) 8), (v.1 - 40#64).toNat + 8 ≤ 56 := by simp [saved]
  have kept1 : Slots u1.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 88#64) 8)) := by
    rw [call1.mem]
    exact slots.changes (push _ _) (lo := 40#64) (n := 56) (clearSpot sp 40#64 56 (by decide))
      fields
  have kept4 := kept1.changes total (lo := 40#64) (n := 56) (fun q mem =>
    (List.mem_append.mp mem).elim (clearSpot sp 40#64 56 (by decide) q)
      (held.idleSlot 40#64 56 (by decide) q)) fields
  have guard4 : readLE u4.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
    (total.read (clear r.guard.2 held.idleGuard)).trans (done.read (keep r.guard))
  have whole : Changes (spots sp [owned 88] ++ seat.idle) s.mem u4.mem := by
    have cover {os : List (Word × Nat)} (fit : Within (owned 88) os) {q : Word × Nat}
        (mem : q ∈ spots sp os) : ∃ r ∈ spots sp [owned 88] ++ seat.idle, Part q r :=
      ⟨(sp + (owned 88).1, (owned 88).2), by simp [spots], owned_part fit mem⟩
    refine (done.parts fun q mem => cover (by decide) mem).trans (total.parts fun q mem => ?_)
    exact (List.mem_append.mp mem).elim (cover fit2)
      fun mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  cases found : cache.known (cache.ecdsaEntry digest key sig) with
  | true =>
    rw [found] at res
    obtain ⟨-, v, path, pt5, mem5, bit5⟩ := hitSite pt4 env4 res
    obtain ⟨-, x, path6, site6, mem6, bit6⟩ := finish pt5 (mem5 ▸ env4) r.room (mem5 ▸ kept4)
      r.guard.1 (mem5 ▸ guard4) r.link fun j mem no => by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd (by decide) no
    exact .code (path.trans path6) (hit found x site6 (by rw [bit6, bit5]; rfl)
      ((mem6.trans mem5) ▸ whole))
  | false =>
    rw [found] at res
    obtain ⟨-, v, path, call, c7, c6, c2, c1⟩ := missSite pt4 env4 res
    have link5 : Changes (spots sp [(18446744073709551608#64, 8)]) u4.mem v.mem := by
      rw [call.mem]; exact push _ _
    exact .code path (miss found v ⟨⟨_, call⟩, path.direction.trans site.direction,
      c7.trans r.thisArg, c6.trans r.vecArg, c2.trans r.keyArg, c1.trans r.hashArg,
      kept4.changes link5 (lo := 40#64) (n := 56) (clearSpot sp 40#64 56 (by decide)) fields,
      whole.trans ((spots_cover link5 (by decide)).mono fun q mem => List.mem_append_left _ mem)⟩)

end BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

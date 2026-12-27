import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CacheGet
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrRequest
import BtcLean.Impl.ISA.Ranges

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
open CacheVerify (block block_part Stack)
open Core (CacheSeat cacheSalt)
open CoreSpend (Calling CallSite)
open Eval.WitnessHash (aligned_add)
open Hasher
open ShaReply (argument)
open StackBlock (Foreign Within Nested spots clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell this data pub hash : Word} {s : State}
  {seat : CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
  {post : State → Prop}

/-- The ranges that may change up to the call of the base class. -/
abbrev spent (sp : Word) (seat : CacheSeat) : List (Word × Nat) :=
  spots sp [(block.1, 4256), (24#64, 32)] ++ seat.idle

/-- The call of the base class after a miss. -/
structure Missed (p : Permissions) (sp cell : Word) (s : State) (seat : CacheSeat)
    (this data len pub hash : Word) (v : State) : Prop where
  /-- The call with the live registers. -/
  call : Calling sp (live s.regs sp cell) v.mem coreRV64VerifySchnorrSignatureBase (here + 134#64) v
  /-- A0 is the checker. -/
  thisArg : v.regs 10 = this
  /-- A1 is the start of the signature. -/
  sigArg : v.regs 11 = data
  /-- A2 is its length. -/
  lenArg : v.regs 12 = len
  /-- A3 is the key. -/
  keyArg : v.regs 13 = pub
  /-- A4 is the signature hash. -/
  hashArg : v.regs 14 = hash
  /-- The caller's registers and the guard. -/
  kept : Kept v.mem sp (readLE s.mem cell 8) s.regs
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [block] ++ seat.idle) s.mem v.mem

/-- The base class returns to the function, which returns the same verdict. The
call changed one range below the frame. -/
theorem Missed.back {len : Word} {v w : State} {ok : Bool} {q : Word × Nat}
    (miss : Missed p sp cell s seat this data len pub hash v)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (site : CallSite sp (live s.regs sp cell) (here + 134#64) w)
    (bit : w.regs 10 = if ok then 1 else 0) (delta : Changes [q] v.mem w.mem)
    (own : Span p.writable q.1 q.2) (frame : Apart q (sp, 112)) (guard : Apart q (cell, 8))
    (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧ CallSite (sp + 112#64) s.regs (s.regs 1) u ∧ u.mem = w.mem ∧
      u.regs 10 = if ok then 1 else 0 := by
  have writes : ∀ q ∈ spots sp [block] ++ seat.idle, Span p.writable q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (r.stack.own (by decide) q) (r.held.idleOwn q)
  have texts := (r.texts.after miss.mem writes).after delta (by simpa using own)
  have env : Env routine p sp w.mem := by
    simpa using r.stack.env (d := 0) texts.verifier texts.services (by decide) (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [block] ++ seat.idle) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear (by decide) q) (idle q)
  have one : Clear [q] (this + 40#64) 1 := .single (object.mono_right (.head (by decide))).reads
  have two : Clear (spots sp [block] ++ seat.idle) (this + 40#64) 1 :=
    clear (r.held.object.head 1 (by decide)).2
      (by simpa using r.held.idleObject.field 0 1 (by decide))
  have store := (delta.read one).trans ((miss.mem.read two).trans r.held.store)
  have same := (delta.read (.single guard.reads)).trans
    (miss.mem.read (clear r.guard.2 r.held.idleGuard))
  have slot (o : Word) (fit : o.toNat + 8 ≤ 112) : Clear [q] (sp + o) 8 :=
    .single (frame.mono_right (Part.at_ (s := (sp, 112)) o 8 fit)).reads
  have kept : Kept w.mem sp (readLE s.mem cell 8) s.regs := by
    refine miss.kept.after delta ?_
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _
      (by decide), slot _ (by decide), slot _ (by decide), by simp⟩
  have pt : Point routine sp w.mem [] (live s.regs sp cell) 134#64 w :=
    ⟨site.pc, site.top, site.kept, .refl⟩
  refine resume pt env r.thisArg (r.held.object.head 1 (by decide)).1 store bit kept rfl
    ⟨r.round, r.guard.1⟩ same r.link fun j _ no => ?_
  simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at no
  simp [live, no]

/-- From its entry the function returns true or calls the base class. -/
theorem probe (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (hit : cache.known (cache.schnorrEntry digest key sig) = true →
      ∀ v, CallSite (sp + 112#64) s.regs (s.regs 1) v → v.regs 10 = 1 →
        Changes (spots sp [block] ++ seat.idle) s.mem v.mem → Served p lib post v)
    (miss : cache.known (cache.schnorrEntry digest key sig) = false →
      ∀ v, Missed p sp cell s seat this data (word sig.length) pub hash v → Served p lib post v) :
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
  have delta : Changes (spots sp [(block.1, 4256), (24#64, 32)]) u1.mem u2.mem := by
    refine reply.mem.mono fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases mem with rfl | rfl
    · exact .inr rfl
    · left
      rw [BitVec.add_assoc]
      rfl
  have fit2 : Within block [(block.1, 4256), (24#64, 32)] := by decide
  have own2 := r.stack.own fit2
  have texts2 := texts1.after delta own2
  have held2 := held1.after delta fit2
  have env2 : Env routine p sp u2.mem := by
    simpa using r.stack.env (d := 0) texts2.verifier texts2.services (by decide) (by decide)
  have pt2 : Point routine sp u1.mem (spent sp seat) (live s.regs sp cell) 68#64 u2 :=
    ⟨reply.pc.trans call1.link, reply.top.trans call1.top, fun j mem =>
      (reply.kept j mem).trans (call1.kept j mem),
      delta.mono fun q mem => List.mem_append_left _ mem⟩
  obtain ⟨u3, path3, call3, b0, b1, b2⟩ := lookupSite pt2 env2 r.thisArg rfl held.even object.1
    held2.store held2.place
  rw [← call3.mem] at texts2 held2
  have low : sp - 4096 = sp + 18446744073709547520#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  have ready : (CacheGet.library p seat cache.known).ready u3 := {
    pc := call3.pc
    text := texts2.lookup
    aligned := by rw [call3.top]; exact r.stack.aligned
    link := by rw [call3.link]; decide
    scratch := by
      rw [call3.top, low]
      exact r.stack.low
    place := b0
    entry := by
      rw [b1]
      refine ⟨Stack.part r.stack.read _ _ (by decide), ?_⟩
      unfold CoreSha.Below
      rw [call3.top, low]
      exact DisjointRead.atOffsets sp (by decide)
    erase := b2
    stored := held2.stored }
  refine .code path3 (.cover lookup ready fun u4 reply4 => ?_)
  obtain ⟨ret, res, delta4⟩ := reply4
  have stored : argument u3.mem (sp + 24#64) 32#64 = cache.schnorrEntry digest key sig := by
    rw [call3.mem]; exact reply.stored
  rw [b1, stored] at res
  rw [call3.top, low, call3.mem] at delta4
  have own4 : ∀ q ∈ (sp + 18446744073709547520#64, 4096) :: seat.idle, Span p.writable q.1 q.2 :=
    fun q mem => (List.mem_cons.mp mem).elim
      (fun eq => by rw [eq]; exact r.stack.low.2) (held.idleOwn q)
  have lowPart : Part (sp + 18446744073709547520#64, 4096) (sp + block.1, 4256) := by
    have := Part.at_ (s := (sp + block.1, 4256)) 160#64 4096
      (by decide : (160#64).toNat + 4096 ≤ 4256)
    rwa [BitVec.add_assoc] at this
  have delta4' : Changes (spent sp seat) u2.mem u4.mem := by
    refine delta4.parts fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(sp + block.1, 4256), by simp [spots], lowPart⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have total := (delta.mono fun q mem => List.mem_append_left seat.idle mem).trans delta4'
  have texts4 := (call3.mem ▸ texts2).after delta4 own4
  have env4 : Env routine p sp u4.mem := by
    simpa using r.stack.env (d := 0) texts4.verifier texts4.services (by decide) (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
      (idle : Clear seat.idle a n) : Clear (spent sp seat) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear fit2 q) (idle q)
  have site := call3.returned ret
  have pt4 : Point routine sp u1.mem (spent sp seat) (live s.regs sp cell) 84#64 u4 :=
    ⟨site.pc, site.top, site.kept, total⟩
  have slot (o : Word) (fit : Within block [(o, 8)])
      (gap : ∀ q ∈ [(block.1, 4256), ((24#64, 32) : Word × Nat)], ∀ i : Fin 8,
        q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
      Clear (spent sp seat) (sp + o) 8 := fun q mem =>
    (List.mem_append.mp mem).elim (clearSpot sp o 8 gap q) (held.idleSlot o 8 fit q)
  have kept0 := framed_kept s.mem sp (readLE s.mem cell 8) s.regs
  have span := framed_span s.mem sp (readLE s.mem cell 8) s.regs
  rw [← call1.mem] at kept0 span
  have kept4 : Kept u4.mem sp (readLE s.mem cell 8) s.regs := by
    refine kept0.after total ?_
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), slot _ (by decide) (by decide),
      slot _ (by decide) (by decide), by simp⟩
  have guard4 : readLE u4.mem cell 8 = readLE s.mem cell 8 :=
    (total.read (clear r.guard.2 held.idleGuard)).trans (done.read (keep r.guard))
  have whole : Changes (spots sp [block] ++ seat.idle) s.mem u4.mem := by
    have cover {os : List (Word × Nat)} (fit : Within block os) {q : Word × Nat}
        (mem : q ∈ spots sp os) : ∃ r ∈ spots sp [block] ++ seat.idle, Part q r :=
      ⟨(sp + block.1, block.2), by simp [spots], block_part fit mem⟩
    refine (done.parts fun q mem => cover in0 mem).trans (total.parts fun q mem => ?_)
    exact (List.mem_append.mp mem).elim (cover fit2)
      fun mem => ⟨q, List.mem_append_right _ mem, .refl⟩
  have rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd → live s.regs sp cell j = s.regs j := by
    intro j _ no
    simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at no
    simp [live, no]
  cases found : cache.known (cache.schnorrEntry digest key sig) with
  | true =>
    rw [found] at res
    obtain ⟨v, path, site, mem, bit⟩ := CacheVerifySchnorr.hit pt4 env4 res kept4 rfl
      ⟨r.round, r.guard.1⟩ guard4 r.link rest
    exact .code path (hit found v site bit (mem ▸ whole))
  | false =>
    rw [found] at res
    obtain ⟨v, path, call, c0, c1, c2, c3, c4⟩ := missSite pt4 env4 res
      ((total.read (slot _ (by decide) (by decide))).trans (span.1.trans r.sigArg))
      ((total.read (slot _ (by decide) (by decide))).trans (span.2.trans r.lenArg))
    refine .code path (miss found v ⟨?_, c0.trans r.thisArg, c1, c2, c3.trans r.keyArg,
      c4.trans r.hashArg, call.mem ▸ kept4, call.mem ▸ whole⟩)
    exact ⟨call.pc, rfl, call.link, call.top, call.kept⟩

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

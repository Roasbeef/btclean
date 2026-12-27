import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.X86.CacheGet
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaRequest

/-!
  # The caching ECDSA verifier on x86-64 after a miss

  If the cache lacks the entry of the signature, the function calls the
  verifier of the base class.

  Checked claims:
  * The function returns the verdict of the base class if the checker does not
    store new entries or if the signature is not valid.
  * Otherwise it passes the entry to the cache and then returns true.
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

/-- The call of the base class after a miss. -/
structure Missed (p : Permissions) (sp : Word) (s : State) (seat : CacheSeat)
    (entry : List UInt8) (this vec pub hash : Word) (v : State) : Prop where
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
  /-- The entry of the signature. -/
  stored : argument v.mem sp 32#64 = entry
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [owned 88] ++ seat.idle) s.mem v.mem

/-- The function keeps the other registers of the caller. -/
theorem rest : ∀ j ∈ calleeSaved, j ∉ [3, 5, 12, 13, 14] →
    live s.regs sp j = s.regs j := by
  intro j mem no
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd (by decide) no

/-- The saved words lie at the offsets from 40 to 96. -/
theorem fields (g : Nat → Word) (guard back : Word) :
    ∀ v ∈ saved g guard back, (v.1 - 40#64).toNat + 8 ≤ 56 := by simp [saved]

/-- A call writes its return link below the frame. -/
theorem push (heap : Memory) (back : Word) :
    Changes (spots sp [(18446744073709551608#64, 8)]) heap (storeLE 8 heap (sp - 8) back) := by
  rw [show sp - 8 = sp + 18446744073709551608#64 from Eval.WitnessHash.link_eq sp]
  exact StackBlock.spotStore (r := (18446744073709551608#64, 8)) (by simp) (by decide) heap _

/-- What the function finds after a call that changed one range below the frame
and the ranges of the cache. -/
private theorem Missed.later {v w : State} {q : Word × Nat}
    (miss : Missed p sp s seat entry this vec pub hash v)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (delta : Changes ([q] ++ seat.idle) v.mem w.mem) (own : UserSpan p.writable q.1 q.2)
    (frame : Apart q (sp, 96)) (guard : Apart q (s.fsBase + 40#64, 8))
    (object : Apart q (this + 40#64, 16)) :
    Env routine p sp w.mem ∧ Slots w.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
        (readLE s.mem (sp + 88#64) 8)) ∧
      readLE w.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 ∧
      readLE w.mem (this + 40#64) 1 = readLE s.mem (this + 40#64) 1 ∧
      readLE w.mem (this + 48#64) 8 = seat.place ∧ argument w.mem sp 32#64 = entry := by
  have writes : ∀ q ∈ spots sp [owned 88] ++ seat.idle, UserSpan p.writable q.1 q.2 :=
    fun q mem => (List.mem_append.mp mem).elim (CacheVerify.own r.room (by decide) q)
      (r.held.idleOwn q)
  have writes2 : ∀ r ∈ [q] ++ seat.idle, UserSpan p.writable r.1 r.2 := fun x mem =>
    (List.mem_append.mp mem).elim (fun mem => List.mem_singleton.mp mem ▸ own) (r.held.idleOwn x)
  have texts := (r.texts.after miss.mem writes).after delta writes2
  have env : Env routine p sp w.mem := by
    simpa using CacheVerify.env (d := 0) r.room texts.verifier texts.services (by decide)
      (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away (block 88) sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [owned 88] ++ seat.idle) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear (by decide) q) (idle q)
  have clear2 {a : Word} {n : Nat} (away : Apart q (a, n)) (idle : Clear seat.idle a n) :
      Clear ([q] ++ seat.idle) a n := fun x mem =>
    (List.mem_append.mp mem).elim (fun mem => List.mem_singleton.mp mem ▸ away.reads) (idle x)
  have field (o : Nat) (n : Nat) (fit : o + n ≤ 16) :
      readLE w.mem (this + 40#64 + BitVec.ofNat 64 o) n =
        readLE s.mem (this + 40#64 + BitVec.ofNat 64 o) n := by
    have part : Part (this + 40#64 + BitVec.ofNat 64 o, n) (this + 40#64, 16) :=
      .at_ (s := (this + 40#64, 16)) _ n (by rw [BitVec.toNat_ofNat]; dsimp only; omega)
    have idle := r.held.idleObject.field o n fit
    exact (delta.read (clear2 (object.mono_right part) idle)).trans
      (miss.mem.read (clear (r.held.object.field o n fit).2 idle))
  have same := (delta.read (clear2 guard r.held.idleGuard)).trans
    (miss.mem.read (clear r.guard.2 r.held.idleGuard))
  have slot (o : Word) {n : Nat} (fit : o.toNat + n ≤ 96) :
      Clear ([q] ++ seat.idle) (sp + o) n :=
    clear2 (frame.mono_right (Part.at_ (s := (sp, 96)) o n fit)) (r.held.idleSlot o n (by
      intro x mem
      rw [List.mem_singleton.mp mem, BitVec.toNat_sub]
      dsimp only
      simp only [BitVec.toNat_ofNat]
      omega))
  have kept := miss.kept.changes delta (lo := 40#64) (n := 56) (slot _ (by decide)) (fields _ _ _)
  have one := field 0 1 (by decide)
  have two := field 8 8 (by decide)
  rw [show this + 40#64 + BitVec.ofNat 64 0 = this + 40#64 from BitVec.add_zero _] at one
  rw [BitVec.add_assoc] at two
  have low := slot 0#64 (n := 32) (by decide)
  rw [show sp + 0#64 = sp from BitVec.add_zero sp] at low
  exact ⟨env, kept, same, one, two.trans r.held.place,
    (delta.argument (len := 32#64) low).trans miss.stored⟩

/-- The base class returns to the function. It returns the same verdict if the
checker does not store the signature. The call changed one range below the
frame. -/
theorem Missed.back {v w : State} {ok : Bool} {q : Word × Nat}
    (miss : Missed p sp s seat entry this vec pub hash v)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 161#64) w)
    (bit : (w.regs 0).truncate 8 = if ok then 1#8 else 0#8)
    (store : ok = true → readLE s.mem (this + 40#64) 1 = 0) (delta : Changes [q] v.mem w.mem)
    (own : UserSpan p.writable q.1 q.2) (frame : Apart q (sp, 96))
    (guard : Apart q (s.fsBase + 40#64, 8)) (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧
      CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) u ∧ u.mem = w.mem ∧
      (u.regs 0).truncate 8 = if ok then 1#8 else 0#8 := by
  obtain ⟨env, kept, same, flag, -, -⟩ :=
    miss.later r (delta.mono fun _ mem => List.mem_append_left _ mem) own frame guard object
  have pt : Point routine sp s.fsBase w.mem [] (live s.regs sp) 161#64 w :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, .refl⟩
  obtain ⟨-, u, path, pt1, mem1, bit1⟩ := baseSite pt env r.thisArg
    (r.held.object.head 1 (by decide)).1 (fun yes => flag.trans (store yes)) bit
  obtain ⟨-, x, path2, site2, mem2, bit2⟩ := finish pt1 (mem1 ▸ env) r.room (mem1 ▸ kept)
    r.guard.1 (mem1 ▸ same) r.link rest
  exact ⟨x, path.trans path2, site2, mem2.trans mem1, bit2 ▸ bit1⟩

/-- A checker that stores new entries passes the entry of a valid signature to
the cache. -/
theorem Missed.save {v w : State} {q : Word × Nat}
    (miss : Missed p sp s seat entry this vec pub hash v)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 161#64) w)
    (bit : (w.regs 0).truncate 8 = 1#8) (store : readLE s.mem (this + 40#64) 1 ≠ 0)
    (delta : Changes [q] v.mem w.mem)
    (own : UserSpan p.writable q.1 q.2) (frame : Apart q (sp, 96))
    (guard : Apart q (s.fsBase + 40#64, 8)) (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧
      Calling sp s.fsBase (live s.regs sp) w.mem coreAMD64SignatureCacheSetBase
        (here + 183#64) u ∧
      u.directionFlag = false ∧ u.regs 7 = seat.place ∧ u.regs 6 = sp ∧
      argument u.mem sp 32#64 = entry := by
  obtain ⟨env, -, -, flag, place, stored⟩ :=
    miss.later r (delta.mono fun _ mem => List.mem_append_left _ mem) own frame guard object
  have pt : Point routine sp s.fsBase w.mem [] (live s.regs sp) 161#64 w :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, .refl⟩
  obtain ⟨-, u, path, call, a7, a6⟩ := saveSite pt env r.thisArg rfl r.held.object.1
    (flag ▸ store) place bit
  refine ⟨u, path, call, path.direction.trans site.direction, a7, a6, ?_⟩
  have low := clearSpot (os := [(18446744073709551608#64, 8)]) sp 0#64 32 (by decide)
  rw [show sp + 0#64 = sp from BitVec.add_zero sp] at low
  rw [call.mem]
  exact ((push _ _).argument (len := 32#64) low).trans stored

/-- When the cache has added the entry, the function returns true. -/
theorem Missed.saved {v w : State} {q : Word × Nat}
    (miss : Missed p sp s seat entry this vec pub hash v)
    (r : Request p sp s seat cache this vec data pub hash digest key sig)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 183#64) w)
    (delta : Changes ([q] ++ seat.idle) v.mem w.mem)
    (own : UserSpan p.writable q.1 q.2) (frame : Apart q (sp, 96))
    (guard : Apart q (s.fsBase + 40#64, 8)) (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧
      CallSite (sp + 96#64) s.fsBase s.regs (readLE s.mem (sp + 88#64) 8) u ∧ u.mem = w.mem ∧
      (u.regs 0).truncate 8 = 1#8 := by
  obtain ⟨env, kept, same, -, -, -⟩ := miss.later r delta own frame guard object
  have pt : Point routine sp s.fsBase w.mem [] (live s.regs sp) 183#64 w :=
    ⟨site.pc, site.top, site.kept, site.tls, site.direction, .refl⟩
  obtain ⟨-, u, path, pt1, mem1, bit1⟩ := savedSite pt env
  obtain ⟨-, x, path2, site2, mem2, bit2⟩ := finish pt1 (mem1 ▸ env) r.room (mem1 ▸ kept)
    r.guard.1 (mem1 ▸ same) r.link rest
  exact ⟨x, path.trans path2, site2, mem2.trans mem1, by rw [bit2, bit1]; rfl⟩

end BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

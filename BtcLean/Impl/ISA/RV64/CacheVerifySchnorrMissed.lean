import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CacheGet
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrRequest
import BtcLean.Impl.ISA.Ranges

/-!
  # The caching Schnorr verifier on RV64 after a miss

  If the cache lacks the entry of the signature, the function calls the
  verifier of the base class.

  Checked claims:
  * The function returns the verdict of the base class if the checker does not
    store new entries or if the signature is not valid.
  * Otherwise it passes the entry to the cache and then returns true.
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

/-- The call of the base class after a miss. -/
structure Missed (p : Permissions) (sp cell : Word) (s : State) (seat : CacheSeat)
    (entry : List UInt8) (this data len pub hash : Word) (v : State) : Prop where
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
  /-- The entry of the signature. -/
  stored : argument v.mem (sp + 24#64) 32#64 = entry
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [block] ++ seat.idle) s.mem v.mem

/-- The function keeps the other registers of the caller. -/
theorem rest : ∀ j ∈ CoreSha.saved, j ∉ table.map Prod.snd →
    live s.regs sp cell j = s.regs j := by
  intro j _ no
  simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at no
  simp [live, no]

/-- What the function finds after a call that changed one range below the frame
and the ranges of the cache. -/
private theorem Missed.later {len : Word} {v w : State} {q : Word × Nat}
    (miss : Missed p sp cell s seat entry this data len pub hash v)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (delta : Changes ([q] ++ seat.idle) v.mem w.mem) (own : Span p.writable q.1 q.2)
    (frame : Apart q (sp, 112)) (guard : Apart q (cell, 8))
    (object : Apart q (this + 40#64, 16)) :
    Env routine p sp w.mem ∧ Kept w.mem sp (readLE s.mem cell 8) s.regs ∧
      readLE w.mem cell 8 = readLE s.mem cell 8 ∧
      readLE w.mem (this + 40#64) 1 = readLE s.mem (this + 40#64) 1 ∧
      readLE w.mem (this + 48#64) 8 = seat.place ∧ argument w.mem (sp + 24#64) 32#64 = entry := by
  have writes : ∀ q ∈ spots sp [block] ++ seat.idle, Span p.writable q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (r.stack.own (by decide) q) (r.held.idleOwn q)
  have writes2 : ∀ r ∈ [q] ++ seat.idle, Span p.writable r.1 r.2 := fun x mem =>
    (List.mem_append.mp mem).elim (fun mem => List.mem_singleton.mp mem ▸ own) (r.held.idleOwn x)
  have texts := (r.texts.after miss.mem writes).after delta writes2
  have env : Env routine p sp w.mem := by
    simpa using r.stack.env (d := 0) texts.verifier texts.services (by decide) (by decide)
  have clear {a : Word} {n : Nat} (away : StackBlock.Away block sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [block] ++ seat.idle) a n := fun q mem =>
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
  have slot (o : Word) {n : Nat} (fit : o.toNat + n ≤ 112) :
      Clear ([q] ++ seat.idle) (sp + o) n :=
    clear2 (frame.mono_right (Part.at_ (s := (sp, 112)) o n fit)) (r.held.idleSlot o n (by
      intro x mem
      rw [List.mem_singleton.mp mem, BitVec.toNat_sub]
      dsimp only
      simp only [BitVec.toNat_ofNat]
      omega))
  have kept : Kept w.mem sp (readLE s.mem cell 8) s.regs := by
    refine miss.kept.after delta ?_
    simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide),
      slot _ (by decide), slot _ (by decide), slot _ (by decide), by simp⟩
  have one := field 0 1 (by decide)
  have two := field 8 8 (by decide)
  rw [show this + 40#64 + BitVec.ofNat 64 0 = this + 40#64 from BitVec.add_zero _] at one
  rw [BitVec.add_assoc] at two
  exact ⟨env, kept, same, one, two.trans r.held.place,
    (delta.argument (len := 32#64) (slot _ (by decide))).trans miss.stored⟩

/-- The base class returns to the function. It returns the same verdict if the
checker does not store the signature. The call changed one range below the
frame. -/
theorem Missed.back {len : Word} {v w : State} {ok : Bool} {q : Word × Nat}
    (miss : Missed p sp cell s seat entry this data len pub hash v)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (site : CallSite sp (live s.regs sp cell) (here + 134#64) w)
    (bit : w.regs 10 = if ok then 1 else 0)
    (store : ok = true → readLE s.mem (this + 40#64) 1 = 0) (delta : Changes [q] v.mem w.mem)
    (own : Span p.writable q.1 q.2) (frame : Apart q (sp, 112)) (guard : Apart q (cell, 8))
    (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧ CallSite (sp + 112#64) s.regs (s.regs 1) u ∧ u.mem = w.mem ∧
      u.regs 10 = if ok then 1 else 0 := by
  obtain ⟨env, kept, same, flag, -, -⟩ :=
    miss.later r (delta.mono fun _ mem => List.mem_append_left _ mem) own frame guard object
  have pt : Point routine sp w.mem [] (live s.regs sp cell) 134#64 w :=
    ⟨site.pc, site.top, site.kept, .refl⟩
  exact resume pt env r.thisArg (r.held.object.head 1 (by decide)).1
    (fun yes => flag.trans (store yes)) bit kept rfl ⟨r.round, r.guard.1⟩ same r.link rest

/-- A checker that stores new entries passes the entry of a valid signature to
the cache. -/
theorem Missed.save {len : Word} {v w : State} {q : Word × Nat}
    (miss : Missed p sp cell s seat entry this data len pub hash v)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (site : CallSite sp (live s.regs sp cell) (here + 134#64) w)
    (bit : w.regs 10 = 1) (store : readLE s.mem (this + 40#64) 1 ≠ 0)
    (delta : Changes [q] v.mem w.mem)
    (own : Span p.writable q.1 q.2) (frame : Apart q (sp, 112)) (guard : Apart q (cell, 8))
    (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧
      Calling sp (live s.regs sp cell) w.mem coreRV64SignatureCacheSetBase (here + 150#64) u ∧
      u.regs 10 = seat.place ∧ u.regs 11 = sp + 24#64 ∧
      argument w.mem (sp + 24#64) 32#64 = entry := by
  obtain ⟨env, -, -, flag, place, stored⟩ :=
    miss.later r (delta.mono fun _ mem => List.mem_append_left _ mem) own frame guard object
  have pt : Point routine sp w.mem [] (live s.regs sp cell) 134#64 w :=
    ⟨site.pc, site.top, site.kept, .refl⟩
  obtain ⟨u, path, call, a0, a1⟩ := saveSite pt env r.thisArg rfl r.held.even r.held.object.1
    (flag ▸ store) place bit
  exact ⟨u, path, call, a0, a1, stored⟩

/-- When the cache has added the entry, the function returns true. -/
theorem Missed.saved {len : Word} {v w : State} {q : Word × Nat}
    (miss : Missed p sp cell s seat entry this data len pub hash v)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (site : CallSite sp (live s.regs sp cell) (here + 150#64) w)
    (delta : Changes ([q] ++ seat.idle) v.mem w.mem)
    (own : Span p.writable q.1 q.2) (frame : Apart q (sp, 112)) (guard : Apart q (cell, 8))
    (object : Apart q (this + 40#64, 16)) :
    ∃ u, CheckedTrace p w u ∧ CallSite (sp + 112#64) s.regs (s.regs 1) u ∧ u.mem = w.mem ∧
      u.regs 10 = 1 := by
  obtain ⟨env, kept, same, -, -, -⟩ := miss.later r delta own frame guard object
  have pt : Point routine sp w.mem [] (live s.regs sp cell) 150#64 w :=
    ⟨site.pc, site.top, site.kept, .refl⟩
  exact CacheVerifySchnorr.saved pt env kept rfl ⟨r.round, r.guard.1⟩ same r.link rest

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

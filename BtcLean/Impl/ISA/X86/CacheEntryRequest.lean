import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.X86.CacheEntryReply

/-!
  # The two functions that compute an entry of Core's signature cache on x86-64

  Both functions copy a salted SHA-256 context of the cache to their frame,
  append the signature hash, the key and the signature, and store the digest
  at the address that the caller gives.

  Checked claims:
  * After the copy the local context holds the salt.
  * Write appends a range that has its bytes from entry and returns the
    context.
  * The state after the epilogue satisfies the reply.
-/

namespace BtcLean.Impl.ISA.X86.CacheEntry

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Sha (Buffered)
open CoreSha (library)
open CoreTap (clear frame)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots clearSpot)

set_option maxRecDepth 65536

/-- A call to the routine `R` with the salted context at `src`. The entry is
stored at `dst`. The stack pointer is `sp` after the prologue, and the return
link is above the frame. -/
structure Request (R : Routine) (salt : List UInt8) (src : Word) (p : Permissions)
    (sp : Word) (s : State) (dst : Word) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = R.base
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + BitVec.ofNat 64 (frame R)
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts [(R.base, R.code)] p s.mem
  /-- The stack of the routine and its calls. -/
  room : StackRoom p 4104 (frame R) 8 sp
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + BitVec.ofNat 64 (frame R)) 8).toNat < 2 ^ 47
  /-- RSI is the place for the entry. -/
  destArg : s.regs 6 = dst
  /-- The salted context is a caller range. -/
  source : Foreign R p sp src 104
  /-- It has absorbed the salt. -/
  salted : Buffered s.mem src salt
  /-- The stack guard is a caller range. -/
  guard : Foreign R p sp (s.fsBase + 40#64) 8
  /-- The place for the entry is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign R p sp dst 32
  /-- It overlaps neither the guard nor the return link. -/
  apart : DisjointRead dst 32 (s.fsBase + 40#64) 8 ∧
    DisjointRead dst 32 (sp + BitVec.ofNat 64 (frame R)) 8

variable {R : Routine} {salt : List UInt8} {p : Permissions} {sp fs src dst a c : Word}
  {s t u : State} {os : List (Word × Nat)} {m : Memory} {g g' : Nat → Word}
  {digest bytes x : List UInt8} {off back len : Word} {post : State → Prop}

/-- The state at entry in terms of its parts. -/
theorem Request.start (r : Request R salt src p sp s dst) :
    s = ⟨R.base, s.regs, s.flags, s.mem, s.fsBase⟩ := by
  obtain ⟨pc, regs, flags, mem, seg⟩ := s
  obtain rfl : pc = R.base := r.pc
  rfl

/-- The code and the stack of the function. -/
theorem Request.env (r : Request R salt src p sp s dst) (size : R.size = 4104 + frame R) :
    Env R p sp s.mem := r.room.env r.texts List.mem_cons_self size

/-- After the prologue the local context holds the salt. -/
theorem Request.seeded (r : Request R salt src p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (words : ∀ k < 13, readLE m (sp + c + BitVec.ofNat 64 (8 * k)) 8 =
      readLE s.mem (src + BitVec.ofNat 64 (8 * k)) 8) :
    Buffered m (sp + c) salt := by
  refine (r.salted.changes done (r.source.2.clear in0)).moved ?_
  refine Core.Sha.argument_blocks (n := 13) (by decide) fun k lt => (words k lt).trans ?_
  exact ((r.source.field (8 * k) 8 (by omega)).keep done in0).symm

/-- After the prologue the function is at a stage whose message is the
salt. -/
theorem Request.opened (r : Request R salt src p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem t.mem) (in0 : Within R [(0, size)])
    (words : ∀ k < 13, readLE t.mem (sp + c + BitVec.ofNat 64 (8 * k)) 8 =
      readLE s.mem (src + BitVec.ofNat 64 (8 * k)) 8)
    (at_ : Point R sp s.fsBase t.mem [] g off t) :
    Stage R sp s.fsBase t.mem (ranges dst sp os) c g salt off t :=
  ⟨at_.rebase _, r.seeded done in0 words⟩

/-- Write appends a range that has its bytes from entry. It returns the
context. -/
theorem append (h : Stage R sp fs m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os)
    (run : CheckedArrives p t (fun u => Call R .write sp fs g' t.mem (sp + c) back u ∧
      u.regs 6 = a ∧ u.regs 2 = len))
    (source : Foreign R p sp a len.toNat) (gap : DisjointRead dst 32 a len.toNat)
    (val : argument m a len = x) (fits : bytes.length + x.length < 2 ^ 64)
    (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m (ranges dst sp os) c g' (bytes ++ x) back v →
      v.regs 0 = sp + c → Served p (library p) post v) :
    Served p (library p) post t := by
  have away := source.2.clear inside
  have obj := away (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩)
  have low := away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)
  have all : Clear (ranges dst sp os) a len.toNat := clear source gap inside
  refine h.toPoint.serve w run Changes.refl user (fun u call more => ?_)
    (fun u call _ => writes_in call (by decide) w.obj) (fun u v call more delta effect pt => ?_)
  · change CoreSha.Source p u (u.regs 6) (u.regs 2).toNat
    rw [more.1, more.2]
    exact ⟨source.1, by rw [call.obj]; exact obj, below_gap call low⟩
  · obtain ⟨grow, back_⟩ := effect
    have pushed : argument u.mem a len = argument t.mem a len := by
      rw [call.mem]
      exact Changes.argument (rs := [(sp + below.1, below.2)])
        (Eval.WitnessHash.linkIn sp _ t.mem (by simp)) (Clear.single low)
    rw [more.1, more.2, pushed, (h.mem.argument all).trans val] at grow
    have := grow bytes (w.entry call h.data) fits
    rw [call.obj] at this
    exact next v ⟨pt, this⟩ (back_.trans call.obj)

/-- The guard still has its value before the epilogue. -/
theorem Request.guarded (r : Request R salt src p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m t.mem) :
    readLE t.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
  (keep.read (clear r.guard r.apart.1 inside)).trans (r.guard.keep done in0)

/-- So has the return link. The two conditions compare offsets. -/
theorem Request.linked (r : Request R salt src p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m)
    (keep : Changes (ranges dst sp os) m t.mem)
    (gap0 : ∀ q ∈ [((0 : Word), size)], ∀ i : Fin 8,
      q.2 ≤ (BitVec.ofNat 64 (frame R) + BitVec.ofNat 64 i.val - q.1).toNat)
    (gap : ∀ q ∈ os, ∀ i : Fin 8,
      q.2 ≤ (BitVec.ofNat 64 (frame R) + BitVec.ofNat 64 i.val - q.1).toNat) :
    readLE t.mem (sp + BitVec.ofNat 64 (frame R)) 8 =
      readLE s.mem (sp + BitVec.ofNat 64 (frame R)) 8 := by
  refine (keep.read fun q mem => ?_).trans (done.read (clearSpot sp _ 8 gap0))
  exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ r.apart.2) (clearSpot sp _ 8 gap q)

/-- The state after the epilogue is a reply. -/
theorem Request.close (r : Request R salt src p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m u.mem)
    (site : CallSite (sp + BitVec.ofNat 64 (frame R) + 8) s.fsBase s.regs
      (readLE s.mem (sp + BitVec.ofNat 64 (frame R)) 8) u)
    (stored : argument u.mem dst 32#64 = digest) : Reply R sp s dst digest u := by
  refine ⟨by rw [r.top]; exact site, stored, ?_⟩
  have block {a b : Memory} {os : List (Word × Nat)}
      (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : Within R os) :
      Changes ([(dst, 32)] ++ [(sp + below.1, R.size)]) a b :=
    StackBlock.spots_block (z := R.zone) h fit
  exact (block (done.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans (block keep inside)

end BtcLean.Impl.ISA.X86.CacheEntry

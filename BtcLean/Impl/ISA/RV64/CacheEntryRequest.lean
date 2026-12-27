import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.RV64.CacheEntryReply
import BtcLean.Impl.ISA.RV64.HasherKept

/-!
  # The two functions that compute an entry of Core's signature cache on RV64

  Both functions copy a salted SHA-256 context of the cache to their frame,
  append the signature hash, the key and the signature, and store the digest
  at the address that the caller gives.

  Checked claims:
  * After the copy the local context holds the salt.
  * Write appends a range that has its bytes from entry and returns the
    context.
  * The state after the epilogue satisfies the reply.
-/

namespace BtcLean.Impl.ISA.RV64.CacheEntry

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open Core.Sha (Buffered seeded_changes seeded_copy)
open CoreSha (Service library)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots clearSpot)

set_option maxRecDepth 65536

/-- A call to the routine `R` with the salted context at `src`. The entry is
stored at `dst`. The stack pointer is `sp` after the prologue. -/
structure Request (R : Routine) (salt : List UInt8) (src : Word) (p : Permissions)
    (sp cell : Word) (s : State) (dst : Word) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = R.base
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + BitVec.ofNat 64 (R.size - 4096)
  /-- The code is mapped and the stack block may be used. -/
  env : Env R p sp s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A1 is the place for the entry. -/
  destArg : s.regs 11 = dst
  /-- The salted context is a caller range. -/
  source : Foreign R p sp src 104
  /-- It is aligned. -/
  even : src.toNat % 8 = 0
  /-- It has absorbed the salt. -/
  salted : Buffered s.mem src salt
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign R p sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign R p sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The place for the entry is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign R p sp dst 32
  /-- It does not overlap the guard. -/
  apart : DisjointRead dst 32 cell 8

variable {R : Routine} {salt : List UInt8} {p : Permissions} {sp src cell dst a c : Word}
  {s t u : State} {n : Nat} {os : List (Word × Nat)} {m : Memory} {g g' : Nat → Word}
  {digest bytes x : List UInt8} {off back len : Word} {post : State → Prop}

/-- The state at entry in terms of its parts. -/
theorem Request.start (r : Request R salt src p sp cell s dst) : s = ⟨R.base, s.regs, s.mem⟩ := by
  obtain ⟨pc, regs, mem⟩ := s
  obtain rfl : pc = R.base := r.pc
  rfl

/-- A caller range apart from the entry survives. -/
theorem clear (away : Foreign R p sp a n) (gap : DisjointRead dst 32 a n) (inside : Within R os) :
    Clear (ranges dst sp os) a n := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (away.2.clear inside q)

/-- A slot of the frame survives. The second condition compares offsets. -/
theorem frame_clear (dest : Foreign R p sp dst 32) (fit : Within R [(c, 8)])
    (gap : ∀ q ∈ os, ∀ i : Fin 8, q.2 ≤ (c + BitVec.ofNat 64 i.val - q.1).toNat) :
    Clear (ranges dst sp os) (sp + c) 8 := by
  refine fun w own => (List.mem_cons.mp own).elim (fun eq => ?_) (clearSpot sp c 8 gap w)
  rw [eq]
  exact (dest.2.clear fit (sp + c, 8) (by simp [spots])).flip

/-- All saved slots survive. -/
theorem slots_clear {table : List (Word × Nat)} {own : Word} (dest : Foreign R p sp dst 32)
    (fit : ∀ q ∈ slots table own, q.2 = 8 ∧ (q.1 - below.1).toNat + 8 ≤ R.size)
    (gap : ∀ o ∈ slots table own, ∀ q ∈ os, ∀ i : Fin 8,
      q.2 ≤ (o.1 + BitVec.ofNat 64 i.val - q.1).toNat) :
    ∀ q ∈ slots table own, Clear (ranges dst sp os) (sp + q.1) q.2 := by
  intro q mem
  rw [(fit q mem).1]
  exact frame_clear dest (by simpa [Within, StackBlock.Within] using (fit q mem).2) (gap q mem)

/-- After the copy, the call of Write is at a stage whose message is the
salt. -/
theorem Request.opened (r : Request R salt src p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (listed : (c, 104) ∈ os)
    (call : Call R .write sp g (Core.Sha.seeded m sp c src) (sp + c) back u) :
    Stage R sp m (ranges dst sp os) c g salt (Service.write.base - R.base) u := by
  refine Call.stage (obj := sp + c) (back := back) ⟨call.pc, rfl, call.top, call.link, call.obj,
    call.kept⟩ ?_ ?_
  · rw [call.mem]
    refine (seeded_changes _ _ _ _).mono fun q mem => List.mem_cons_of_mem _ ?_
    rw [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
    exact List.mem_map.mpr ⟨_, listed, mem.symm⟩
  · rw [call.mem]
    exact (r.salted.changes done (r.source.2.clear in0)).moved (seeded_copy _ _ _ _)

/-- Write appends a range that has its bytes from entry. It returns the
context. -/
theorem append (h : Stage R sp m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os)
    (run : CheckedArrives p t (fun u => Call R .write sp g' t.mem (sp + c) back u ∧
      u.regs 11 = a ∧ u.regs 12 = len))
    (source : Foreign R p sp a len.toNat) (gap : DisjointRead dst 32 a len.toNat)
    (val : argument m a len = x) (fits : bytes.length + x.length < 2 ^ 64)
    (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m (ranges dst sp os) c g' (bytes ++ x) back v →
      v.regs 10 = sp + c → Served p (library p) post v) :
    Served p (library p) post t := by
  have away := source.2.clear inside
  exact h.write w run Changes.refl (ts := []) (by simp) (by simp [Clear])
    ((h.mem.argument (clear source gap inside)).trans val) source.1
    (away (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩))
    (away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)) fits even next

/-- The guard still has its value before the epilogue. -/
theorem Request.guarded (r : Request R salt src p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m t.mem) :
    readLE t.mem cell 8 = readLE s.mem cell 8 :=
  (keep.read (clear r.guard r.apart inside)).trans (r.guard.keep done in0)

/-- The state after the epilogue is a reply. -/
theorem Request.close (r : Request R salt src p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m u.mem)
    (pc : u.pc = s.regs 1) (top : u.regs 2 = sp + BitVec.ofNat 64 (R.size - 4096))
    (kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j)
    (stored : argument u.mem dst 32#64 = digest) : Reply R sp s dst digest u := by
  refine ⟨pc, top.trans r.top.symm, kept, stored, ?_⟩
  have block {a b : Memory} {os : List (Word × Nat)}
      (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : Within R os) :
      Changes ([(dst, 32)] ++ [(sp + below.1, R.size)]) a b :=
    StackBlock.spots_block (z := R.zone) h fit
  exact (block (done.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans (block keep inside)

end BtcLean.Impl.ISA.RV64.CacheEntry

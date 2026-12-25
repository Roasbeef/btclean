import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.X86.CoreTapDigest
import BtcLean.Impl.ISA.X86.CoreTapReply
import BtcLean.Impl.ISA.X86.CoreTapRequest
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The start and the end of Core's tagged hash functions on x86-64

  Checked claims:
  * The local context holds the prefix of the tag after the copy.
  * Caller ranges, the return link and saved slots survive the writes of the
    function.
  * The state after the epilogue satisfies the reply.
-/

namespace BtcLean.Impl.ISA.X86.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots clearSpot)

set_option maxRecDepth 65536

variable {R : Routine} {name : String} {tag : Word} {p : Permissions} {sp dst a c lo : Word}
  {s t u : State} {n : Nat} {os : List (Word × Nat)} {m : Memory} {g : Nat → Word}
  {digest : List UInt8} {vals : List (Word × Word)}

/-- The state at entry in terms of its parts. -/
theorem Request.start (r : Request R name tag p sp s dst) :
    s = ⟨R.base, s.regs, s.flags, s.mem, s.fsBase⟩ := by
  obtain ⟨pc, regs, flags, mem, seg⟩ := s
  obtain rfl : pc = R.base := r.pc
  rfl

/-- The code and the stack of the function. -/
theorem Request.env (r : Request R name tag p sp s dst) (size : R.size = 4104 + frame R) :
    Env R p sp s.mem := r.room.env r.texts List.mem_cons_self size

/-- A caller range apart from the result survives. -/
theorem clear (away : Foreign R p sp a n) (gap : DisjointRead dst 32 a n) (inside : Within R os) :
    Clear (ranges dst sp os) a n := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (away.2.clear inside q)

/-- A range of the frame survives when no write starts in it. -/
theorem slot (dest : Foreign R p sp dst 32) (o : Word) (n : Nat)
    (fit : (o - below.1).toNat + n ≤ R.size)
    (gap : ∀ q ∈ os, ∀ i : Fin n, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
    Clear (ranges dst sp os) (sp + o) n := by
  refine fun q mem => (List.mem_cons.mp mem).elim (fun eq => ?_) (clearSpot sp o n gap q)
  rw [eq]
  exact (dest.2.clear (os := [(o, n)]) (by simpa [Within, StackBlock.Within] using fit)
    (sp + o, n) (by simp [spots])).flip

/-- After the prologue the local context holds the prefix of the tag. -/
theorem Request.seeded (r : Request R name tag p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (words : ∀ k < 13, readLE m (sp + c + BitVec.ofNat 64 (8 * k)) 8 =
      readLE s.mem (tag + BitVec.ofNat 64 (8 * k)) 8) :
    Buffered m (sp + c) (tagPrefix name) := by
  refine (r.tag.changes done (r.tagArea.2.clear in0)).moved ?_
  refine Core.Sha.argument_blocks (n := 13) (by decide) fun k lt => (words k lt).trans ?_
  exact ((r.tagArea.field (8 * k) 8 (by omega)).keep done in0).symm

/-- The guard still has its value before the epilogue. -/
theorem Request.guarded (r : Request R name tag p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m t.mem) :
    readLE t.mem (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 :=
  (keep.read (clear r.guard r.apart.1 inside)).trans (r.guard.keep done in0)

/-- So has the return link. The two conditions compare offsets. -/
theorem Request.linked (r : Request R name tag p sp s dst) {size : Nat}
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
theorem Request.close (r : Request R name tag p sp s dst) {size : Nat}
    (done : Changes (spots sp [(0, size)]) s.mem m) (in0 : Within R [(0, size)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m u.mem)
    (site : CallSite (sp + BitVec.ofNat 64 (frame R) + 8) s.fsBase s.regs
      (readLE s.mem (sp + BitVec.ofNat 64 (frame R)) 8) u) (res : u.regs 0 = dst)
    (stored : argument u.mem dst 32#64 = digest) : Reply R sp s dst digest u := by
  refine ⟨by rw [r.top]; exact site, res, stored, ?_⟩
  have block {a b : Memory} {os : List (Word × Nat)}
      (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : Within R os) :
      Changes ([(dst, 32)] ++ [(sp + below.1, R.size)]) a b :=
    StackBlock.spots_block (z := R.zone) h fit
  exact (block (done.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans (block keep inside)

end BtcLean.Impl.ISA.X86.CoreTap

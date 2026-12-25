import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.RV64.CoreTapDigest
import BtcLean.Impl.ISA.RV64.CoreTapReply
import BtcLean.Impl.ISA.RV64.CoreTapRequest
import BtcLean.Impl.ISA.RV64.HasherKept

/-!
  # The start and the end of Core's tagged hash functions on RV64

  Checked claims:
  * The local context holds the prefix of the tag after the copy.
  * Caller ranges and saved slots survive the writes of the function.
  * The state after the epilogue satisfies the reply.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered seeded_changes seeded_copy)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots clearSpot)

set_option maxRecDepth 65536

variable {R : Routine} {name : String} {tag : Word} {p : Permissions} {sp cell dst a c : Word}
  {s t u : State} {n : Nat} {os : List (Word × Nat)} {m : Memory} {g : Nat → Word}
  {digest : List UInt8} {table : List (Word × Nat)} {own back : Word}

/-- The state at entry in terms of its parts. -/
theorem Request.start (r : Request R name tag p sp cell s dst) :
    s = ⟨R.base, s.regs, s.mem⟩ := by
  obtain ⟨pc, regs, mem⟩ := s
  obtain rfl : pc = R.base := r.pc
  rfl

/-- A caller range apart from the result survives. -/
theorem clear (away : Foreign R p sp a n) (gap : DisjointRead dst 32 a n) (inside : Within R os) :
    Clear (ranges dst sp os) a n := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (away.2.clear inside q)

/-- A slot of the frame survives. -/
theorem slot (dest : Foreign R p sp dst 32) (o : Word) (fit : (o - below.1).toNat + 8 ≤ R.size)
    (gap : ∀ q ∈ os, ∀ i : Fin 8, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
    Clear (ranges dst sp os) (sp + o) 8 := by
  refine fun q mem => (List.mem_cons.mp mem).elim (fun eq => ?_) (clearSpot sp o 8 gap q)
  rw [eq]
  exact (dest.2.clear (os := [(o, 8)]) (by simpa [Within, StackBlock.Within] using fit)
    (sp + o, 8) (by simp [spots])).flip

/-- All saved slots survive. The two conditions compare offsets. -/
theorem slots_clear (dest : Foreign R p sp dst 32)
    (fit : ∀ q ∈ slots table own, q.2 = 8 ∧ (q.1 - below.1).toNat + 8 ≤ R.size)
    (gap : ∀ o ∈ slots table own, ∀ q ∈ os, ∀ i : Fin 8,
      q.2 ≤ (o.1 + BitVec.ofNat 64 i.val - q.1).toNat) :
    ∀ q ∈ slots table own, Clear (ranges dst sp os) (sp + q.1) q.2 := by
  intro q mem
  rw [(fit q mem).1]
  exact slot dest q.1 (fit q mem).2 (gap q mem)

/-- The copy of the global context changes only the local one, which then
holds the prefix of the tag. -/
theorem Request.seeded (r : Request R name tag p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (listed : (c, 104) ∈ os) :
    Changes (ranges dst sp os) m (Core.Sha.seeded m sp c tag) ∧
      Buffered (Core.Sha.seeded m sp c tag) (sp + c) (tagPrefix name) := by
  constructor
  · refine (seeded_changes _ _ _ _).mono fun q mem => List.mem_cons_of_mem _ ?_
    rw [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
    exact List.mem_map.mpr ⟨_, listed, mem.symm⟩
  · exact (r.tag.changes done (r.tagArea.2.clear in0)).moved (seeded_copy _ _ _ _)

/-- After the copy, the call of Write is at a stage whose message is the
prefix of the tag. -/
theorem Request.opened (r : Request R name tag p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (listed : (c, 104) ∈ os) (copied : u.mem = Core.Sha.seeded m sp c tag)
    (call : Call R .write sp g u.mem (sp + c) back u) :
    Stage R sp m (ranges dst sp os) c g (tagPrefix name)
      (CoreSha.Service.write.base - R.base) u := by
  have := r.seeded done in0 listed
  rw [← copied] at this
  exact call.stage this.1 this.2

/-- The guard still has its value before the epilogue. -/
theorem Request.guarded (r : Request R name tag p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m t.mem) :
    readLE t.mem cell 8 = readLE s.mem cell 8 :=
  (keep.read (clear r.guard r.apart inside)).trans (r.guard.keep done in0)

/-- The state after the epilogue is a reply. -/
theorem Request.close (r : Request R name tag p sp cell s dst) {frame : Nat}
    (done : Changes (spots sp [(0#64, frame)]) s.mem m) (in0 : Within R [(0#64, frame)])
    (inside : Within R os) (keep : Changes (ranges dst sp os) m u.mem)
    (pc : u.pc = s.regs 1) (top : u.regs 2 = sp + BitVec.ofNat 64 (R.size - 4096))
    (kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j) (res : u.regs 10 = dst)
    (stored : argument u.mem dst 32#64 = digest) : Reply R sp s dst digest u := by
  refine ⟨pc, top.trans r.top.symm, kept, res, stored, ?_⟩
  have block {a b : Memory} {os : List (Word × Nat)}
      (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : Within R os) :
      Changes ([(dst, 32)] ++ [(sp + below.1, R.size)]) a b :=
    StackBlock.spots_block (z := R.zone) h fit
  exact (block (done.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans (block keep inside)

end BtcLean.Impl.ISA.RV64.CoreTap

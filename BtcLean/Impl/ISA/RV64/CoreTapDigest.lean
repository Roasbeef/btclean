import BtcLean.Impl.ISA.RV64.HasherStage
import BtcLean.Impl.ISA.RV64.HasherWriter

/-!
  # The digest of a tagged hash on RV64

  The result of a tagged hash function is a 32-byte buffer outside its stack
  block. Core clears it with memset and passes it to Finalize.

  Checked claims:
  * A range that the function does not change is appended with its bytes at
    entry, and a length with its compact encoding.
  * memset leaves the message in the context.
  * The result buffer receives the SHA-256 hash of the message.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open Core.Sha (Buffered)
open CoreSha (Service library)
open Eval.WitnessHash (below below_eq)
open BtcLean.Serialize
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {R : Routine} {p : Permissions} {sp c dst off back : Word} {m : Memory}
  {rs : List (Word × Nat)} {g g' : Nat → Word} {bytes : List UInt8} {t : State}
  {post : State → Prop}

/-- memset clears the result and leaves the message in the context. -/
theorem Stage.fill (h : Stage R sp m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .fill sp g' t.mem dst back u ∧
      u.regs 12 = 32#64))
    (out : (dst, 32) ∈ rs) (apart : DisjointRead (sp + c) 104 dst 32)
    (low : DisjointRead (sp + below.1) 4096 dst 32) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m rs c g' bytes back v → Served p (library p) post v) :
    Served p (library p) post t := by
  have ranges {u : State} (call : Call R .fill sp g' t.mem dst back u) (more : u.regs 12 = 32#64) :
      Service.writes u .fill = [(sp + below.1, below.2), (dst, 32)] := by
    change [(u.regs 2 - 4096, 4096), (u.regs 10, (u.regs 12).toNat)] = _
    rw [call.top, below_eq, call.obj, more]
    rfl
  refine h.toPoint.serve w.env w.own run Changes.refl even (fun u call more => ?_)
    (fun u call more => ?_) (fun u v call more delta _ pt => ?_)
  · change Span _ _ _ ∧ CoreSha.Below _ _ _
    rw [more, call.obj]
    exact ⟨w.own _ out, below_gap call low⟩
  · rw [ranges call more]
    simpa using ⟨w.low, out⟩
  · rw [ranges call more, call.mem] at delta
    refine next v ⟨pt, h.data.changes delta fun q mem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact w.apart
    · exact apart.flip

/-- The changed ranges of a function with its result at `dst`. -/
abbrev ranges (dst sp : Word) (os : List (Word × Nat)) : List (Word × Nat) :=
  (dst, 32) :: spots sp os

/-- The writer facts for a function that also writes its result. -/
theorem Writer.result {os : List (Word × Nat)} (w : Writer R p sp c m (spots sp os))
    (own : Span p.writable dst 32) : Writer R p sp c m (ranges dst sp os) :=
  ⟨w.env, fun r mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ own) (w.own r),
    List.mem_cons_of_mem _ w.low, List.mem_cons_of_mem _ w.obj, w.slot, w.fits, w.apart⟩

/-- A state at the entry of a service is also a stage of the routine. -/
theorem Call.stage {k : Service} {u : State} {obj : Word}
    (call : Call R k sp g u.mem obj back u) (keep : Changes rs m u.mem)
    (data : Buffered u.mem (sp + c) bytes) :
    Stage R sp m rs c g bytes (k.base - R.base) u := by
  refine ⟨⟨?_, call.top, call.kept, keep⟩, data⟩
  rw [call.pc, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Write appends a range that has its bytes from entry. -/
theorem Stage.direct {os : List (Word × Nat)} {src len : Word} {x : List UInt8}
    (h : Stage R sp m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os)
    (run : CheckedArrives p t (fun u => Call R .write sp g' t.mem (sp + c) back u ∧
      u.regs 11 = src ∧ u.regs 12 = len))
    (source : Foreign R p sp src len.toNat) (gap : DisjointRead dst 32 src len.toNat)
    (val : argument m src len = x) (fits : bytes.length + x.length < 2 ^ 64)
    (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m (ranges dst sp os) c g' (bytes ++ x) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have clear := source.2.clear inside
  have all : Clear (ranges dst sp os) src len.toNat := fun q mem =>
    (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (clear q)
  exact h.write w run Changes.refl (ts := []) (by simp) (by simp [Clear])
    ((h.mem.argument all).trans val) source.1
    (clear (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩))
    (clear (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)) fits even
    fun u next' _ => next u next'

/-- WriteCompactSize appends the encoding of A1. -/
theorem Stage.count {n : Word} (h : Stage R sp m rs c g bytes off t) (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .count sp g' t.mem (sp + c) back u ∧
      u.regs 11 = n))
    (fits : bytes.length + 9 < 2 ^ 64) (even : (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Stage R sp m rs c g'
      (bytes ++ CompactSize.encode (UInt64.ofBitVec n)) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own run Changes.refl even
    (fun u call _ => w.receiver call) (fun u call _ => w.pair call)
    (fun u v call more _ effect pt => ?_)
  have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 10)
      (CompactSize.encode (UInt64.ofBitVec (u.regs 11))) := effect
  rw [call.mem, call.obj, more] at grow
  have := CompactSize.encode_length_le (UInt64.ofBitVec n)
  exact next v ⟨pt, grow bytes h.data (by omega)⟩

/-- The result is cleared and receives the digest of the message. -/
theorem Stage.deliver {os : List (Word × Nat)} {mid : Word}
    (h : Stage R sp m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os) (dest : Foreign R p sp dst 32)
    (clear : CheckedArrives p t (fun u => Call R .fill sp g t.mem dst mid u ∧
      u.regs 12 = 32#64))
    (digest : ∀ v, Point R sp m (ranges dst sp os) g mid v → Env R p sp v.mem →
      CheckedArrives p v (fun u => Call R .finalize sp g v.mem (sp + c) back u ∧
        u.regs 11 = dst))
    (even : (R.base + mid).toNat % 2 = 0 ∧ (R.base + back).toNat % 2 = 0)
    (next : ∀ v, Point R sp m (ranges dst sp os) g back v →
      argument v.mem dst 32#64 = Sha256.sha256 bytes → Served p (library p) post v) :
    Served p (library p) post t := by
  have away := dest.2.clear inside
  have obj := away (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩)
  have low := away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)
  refine h.fill w clear List.mem_cons_self obj low even.1 fun v h1 => ?_
  exact h1.finalize w (digest v h1.toPoint (w.env.after h1.mem w.own)) Changes.refl (ts := [])
    (by simp) (by simp [Clear]) List.mem_cons_self obj low even.2 next

end BtcLean.Impl.ISA.RV64.Hasher

import BtcLean.Impl.ISA.X86.HasherStage
import BtcLean.Impl.ISA.X86.HasherWriter
import BtcLean.Impl.ISA.X86.WitnessHashFinish

/-!
  # The digest of a tagged hash on x86-64

  The result of a tagged hash function is a 32-byte buffer outside its stack
  block. Core clears it inline and passes it to Finalize.

  Checked claims:
  * A range that the function does not change is appended with its bytes at
    entry, and a length with its compact encoding.
  * The result buffer receives the SHA-256 hash of the message.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Sha (Buffered)
open CoreSha (library)
open Eval.WitnessHash (below cleared cleared_changes)
open BtcLean.Serialize
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {R : Routine} {p : Permissions} {sp fs c dst off back : Word} {m : Memory}
  {rs : List (Word × Nat)} {g g' : Nat → Word} {bytes : List UInt8} {t : State}
  {post : State → Prop}

/-- The changed ranges of a function with its result at `dst`. -/
abbrev ranges (dst sp : Word) (os : List (Word × Nat)) : List (Word × Nat) :=
  (dst, 32) :: spots sp os

/-- The writer facts for a function that also writes its result. -/
theorem Writer.result {os : List (Word × Nat)} (w : Writer R p sp c m (spots sp os))
    (own : UserSpan p.writable dst 32) : Writer R p sp c m (ranges dst sp os) :=
  ⟨w.env, fun r mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ own) (w.own r),
    List.mem_cons_of_mem _ w.low, List.mem_cons_of_mem _ w.obj, w.fits, w.apart⟩

/-- Write appends a range that has its bytes from entry. -/
theorem Stage.direct {os : List (Word × Nat)} {src len : Word} {x : List UInt8}
    (h : Stage R sp fs m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os)
    (run : CheckedArrives p t (fun u => Call R .write sp fs g' t.mem (sp + c) back u ∧
      u.regs 6 = src ∧ u.regs 2 = len))
    (source : Foreign R p sp src len.toNat) (gap : DisjointRead dst 32 src len.toNat)
    (val : argument m src len = x) (fits : bytes.length + x.length < 2 ^ 64)
    (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m (ranges dst sp os) c g' (bytes ++ x) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  have clear := source.2.clear inside
  have all : Clear (ranges dst sp os) src len.toNat := fun q mem =>
    (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (clear q)
  exact h.write w run Changes.refl (ts := []) (by simp) (by simp [Clear])
    ((h.mem.argument all).trans val) source.1
    (clear (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩))
    (clear (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)) fits user
    fun u next' _ => next u next'

/-- WriteCompactSize appends the encoding of RSI. -/
theorem Stage.count {n : Word} (h : Stage R sp fs m rs c g bytes off t)
    (w : Writer R p sp c m rs)
    (run : CheckedArrives p t (fun u => Call R .count sp fs g' t.mem (sp + c) back u ∧
      u.regs 6 = n))
    (fits : bytes.length + 9 < 2 ^ 64) (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage R sp fs m rs c g'
      (bytes ++ CompactSize.encode (UInt64.ofBitVec n)) back v →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w run Changes.refl user (fun _ _ _ => trivial)
    (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call more _ effect pt => ?_)
  have grow : Core.Sha.Absorbed u.mem v.mem (u.regs 7)
      (CompactSize.encode (UInt64.ofBitVec (u.regs 6))) := effect
  rw [more] at grow
  have := grow bytes (h.entry w call (ts := []) Changes.refl (by simp [Clear])) (by
    have := CompactSize.encode_length_le (UInt64.ofBitVec n)
    omega)
  rw [call.obj] at this
  exact next v ⟨pt, this⟩

/-- The result is cleared and receives the digest of the message. -/
theorem Stage.deliver {os : List (Word × Nat)}
    (h : Stage R sp fs m (ranges dst sp os) c g bytes off t)
    (w : Writer R p sp c m (ranges dst sp os)) (inside : Within R os)
    (listed : below ∈ os ∧ (c, 104) ∈ os) (dest : Foreign R p sp dst 32)
    (run : CheckedArrives p t (fun u =>
      Call R .finalize sp fs g (cleared t.mem dst) (sp + c) back u ∧ u.regs 6 = dst))
    (user : (R.base + back).toNat < 2 ^ 47)
    (next : ∀ v, Point R sp fs m (ranges dst sp os) g back v →
      argument v.mem dst 32#64 = Sha256.sha256 bytes → Served p (library p) post v) :
    Served p (library p) post t := by
  have away := dest.2.clear inside
  have obj := away (sp + c, 104) (List.mem_map.mpr ⟨_, listed.2, rfl⟩)
  have low := away (sp + below.1, below.2) (List.mem_map.mpr ⟨_, listed.1, rfl⟩)
  exact h.finalize w run (cleared_changes t.mem dst) (by simp) (Clear.single obj.flip)
    List.mem_cons_self obj low user next

end BtcLean.Impl.ISA.X86.Hasher

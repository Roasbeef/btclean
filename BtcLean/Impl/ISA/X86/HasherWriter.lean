import BtcLean.Impl.ISA.X86.HasherEnv

/-!
  # A hash context in the frame of an x86-64 hashing routine

  Each group of calls shares one receiver in the frame and one list of
  ranges that may change. These facts stay fixed over the whole group.

  Checked claims:
  * Ranges at fixed offsets in the stack block give all of these facts.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)
open Eval.WitnessHash (below)

set_option maxRecDepth 65536

/-- The static facts shared by all writes to the context at offset `c`. -/
structure Writer (R : Routine) (p : Permissions) (sp c : Word) (m : Memory)
    (rs : List (Word × Nat)) : Prop where
  /-- The mapped code and stack block. -/
  env : Env R p sp m
  /-- All changed ranges are writable. -/
  own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2
  /-- The stack below the frame may change. -/
  low : (sp + below.1, below.2) ∈ rs
  /-- The context may change. -/
  obj : (sp + c, 104) ∈ rs
  /-- It ends inside the frame. -/
  fits : (c - below.1).toNat + 104 ≤ R.size
  /-- It lies above the stack used by calls. -/
  apart : DisjointRead (sp + below.1) 4104 (sp + c) 104

/-- Ranges in the stack block that include the context and the stack used
by calls. -/
theorem Env.writer {R : Routine} {p : Permissions} {sp c : Word} {m : Memory}
    {os : List (Word × Nat)} (env : Env R p sp m) (fit : Within R os) (lo : below ∈ os)
    (obj : (c, 104) ∈ os) (fits : (c - below.1).toNat + 104 ≤ R.size)
    (gap : ∀ i : Fin 104, 4104 ≤ (c + BitVec.ofNat 64 i.val - below.1).toNat) :
    Writer R p sp c m (spots sp os) := by
  refine ⟨env, ?_, List.mem_map.mpr ⟨_, lo, rfl⟩, List.mem_map.mpr ⟨_, obj, rfl⟩, fits,
    DisjointRead.atOffsets sp gap⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 (fit q inside)

end BtcLean.Impl.ISA.X86.Hasher

import BtcLean.Impl.ISA.Symbolic.Region

/-!
  # The facts that the search for region facts uses

  The search sorts the hypotheses of a goal by what they say about memory.
-/

namespace BtcLean.Impl.ISA.Symbolic

open Lean

/-- The hypotheses about memory. -/
structure Facts where
  /-- Two apart regions with the proof. -/
  aparts : Array (Region × Region × Expr) := #[]
  /-- Lists of apart regions with the list and the proof. -/
  lists : Array (Array Region × Expr × Expr) := #[]
  /-- Readable regions: the permission, the alignment and proofs of both. -/
  shown : Array (Expr × Expr × Region × Expr) := #[]
  /-- Regions with both permissions. -/
  owned : Array (Expr × Expr × Expr × Region × Expr) := #[]
  /-- Regions that are never written. -/
  fixed : Array (Expr × Region × Expr) := #[]
  /-- Changes: the list, the old and the new memory. -/
  changes : Array (Expr × Expr × Expr × Expr) := #[]
  /-- Copies: the old and the new memory, the destination, the source and the size. -/
  copies : Array (Expr × Expr × Region × Expr × Expr) := #[]
  /-- Cleared ranges. -/
  zeros : Array (Expr × Region × Expr) := #[]
  /-- Equations about reads: the memory, the address, the size and the value. -/
  values : Array (Expr × Address × Expr × Expr × Expr) := #[]
  /-- Kept ranges: the list, the changed ranges, the old and the new memory. -/
  spares : Array (Array Region × Expr × Expr × Expr × Expr × Expr) := #[]
  /-- Addresses with their first values: the set, the first memory and the memory. -/
  stills : Array (Expr × Expr × Expr × Expr) := #[]
  /-- Regions inside a set of addresses. -/
  withins : Array (Expr × Region × Expr) := #[]
  /-- A region that avoids a list of regions. -/
  aways : Array (Region × Array Region × Expr × Expr) := #[]
  /-- Lists of regions that avoid a set of addresses. -/
  skirts : Array (Expr × Array Region × Expr × Expr) := #[]

end BtcLean.Impl.ISA.Symbolic

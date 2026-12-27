import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockRules.Encoding
import BtcLean.Impl.ISA.X86.Chain.HashRoom

/-!
  # The state of btcd's Tx.Hash on x86-64

  The state in the middle of the method with the stored bytes, and tactics to use it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The state in the middle of Tx.Hash with the stored bytes. -/
structure HashState (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes_ new : List (Word × Nat)) (cost k : Nat) (b o c : Word) (tx : Tx)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551368#64) G.deep
    (hashRanges (u 4) b o) ((u 4, 8) :: (b + 24#64, 8) :: (c, 1) :: hashRanges (u 4) b o) new k m
  /-- The function is loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 240 u start r m
  /-- The argument. -/
  self : readLE m (u 4 + 8#64) 8 = b
  /-- The place for the hash. -/
  place : readLE m (u 4 + 18446744073709551592#64) 8 = o
  /-- The pointer to the flag. -/
  flag : readLE m (b + 24#64) 8 = c
  /-- The flag. -/
  bit : readLE m c 1 = if carries tx then 1#64 else 0#64

/-- Name the facts about a part of Tx.Hash. -/
macro (name := hashResumeTactic) "hash_resume " rt:ident room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (obtain ⟨$(id `frame), $(id `below), $(id `top), $(id `link), $(id `thread),
       ⟨$(id `low_zero), $(id `high_zero)⟩, $(id `spill), $(id `obj), $(id `fa), $(id `la),
       $(id `sa), $(id `oa), $(id `ga)⟩ := $room
     obtain ⟨$(id `now), $(id `code), ⟨$(id `top_now), $(id `base_now), $(id `thread_now),
       $(id `low_now), $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩,
       $(id `self), $(id `place), $(id `flag), $(id `bit)⟩ := $st
     have $(id `barrier) := ($rt).flag
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove that the state is that of Tx.Hash with the stored bytes. -/
macro (name := hashStateTactic) "hash_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway, ?_, ?_, ?_, ?_⟩ <;>
    first | with_reducible assumption | (simp only [readMemory]; done))

end BtcLean.Impl.ISA.X86.Chain

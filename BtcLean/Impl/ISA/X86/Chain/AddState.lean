import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.X86.Chain.AddRoom

/-!
  # The state of the merkle store's method add on x86-64

  The state in the middle of the method, and tactics to use it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The state in the middle of the method. -/
structure AddState (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes_ new : List (Word × Nat)) (cost k : Nat) (s d : Word) (cap : Nat)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551464#64) (G.deep + 112)
    (storeRanges (u 4) s d cap) ((u 4, 8) :: storeRanges (u 4) s d cap) new k m
  /-- The function is loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 144 u start r m

/-- Name the facts about a part of the method. -/
macro (name := addResumeTactic) "add_resume " room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (obtain ⟨$(id `frame), $(id `below), $(id `top), $(id `link), $(id `thread),
       ⟨$(id `low_zero), $(id `high_zero)⟩, $(id `store), $(id `array), $(id `args), $(id `fa),
       $(id `sa), $(id `aa), $(id `slim)⟩ := $room
     obtain ⟨$(id `now), $(id `code), ⟨$(id `top_now), $(id `base_now), $(id `thread_now),
       $(id `low_now), $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩⟩ := $st
     unfold storeRanges at $(id `now):ident
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove that the state is one in the middle of the method. -/
macro (name := addStateTactic) "add_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway⟩)

end BtcLean.Impl.ISA.X86.Chain

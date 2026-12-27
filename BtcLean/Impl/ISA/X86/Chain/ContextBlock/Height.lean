import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Height
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeightBytes
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeightCopy
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeightStart
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.SignByte

/-!
  # The expected start of the coinbase input in ContextualCheckBlock of Core on x86-64

  `height`: the function builds the script that starts with the height of the block.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (large_height)
open BtcLean.Impl.ISA.RV64.Chain (room_fewer)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word}
  {m : Memory} {r u : Nat → Word} {g : Flags} {n : Nat} {post : State → Prop}

/-- The expected start of the coinbase input. -/
theorem height (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (space : ∃ j, H.room m (j + 6))
    (small : n < 2 ^ 31) (desk : Desk p r u m) (u3 : u 3 = BitVec.ofNat 64 n)
    (next : ∀ u g heap, Expected p H r m 6 (coinbaseHeightPrefix n) u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1427#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 484#64, u, g, m, fs⟩ post := by
  obtain ⟨j, space⟩ := space
  refine heightStart stack stackTaken small desk u3
    (fun u g heap _ now => next u g heap { now with since := now.since.less (by omega) })
    fun u g heap large now u1 u13 u15 => ?_
  obtain ⟨low, top, split, -⟩ := Script.ScriptNum.magnitudeBytes_eq_append (n := n) (by omega)
  have ⟨len, script⟩ := large_height large small split
  refine digits host heaps stack stackTaken ⟨j, room_fewer (n := 1) space⟩ n (by omega) (by omega)
    (by rw [split]; simp; omega) now (by simpa using u1) u13 (by simpa using u15)
    fun u g heap b cap now u1 u13 => ?_
  rw [List.nil_append, split] at now u1
  refine signTest stack stackTaken small now u1 u13 (fun u g heap plain now => ?_)
    fun u' g high now same u13 => ?_
  · rw [ite_eq_left plain] at script
    refine heightEnd host heaps stack stackTaken (by simp) (by simp; omega) now
      fun u g heap now => next u g heap ?_
    rw [script]
    exact { now with since := now.since.less (by simp; omega) }
  · rw [ite_eq_right (by omega)] at script
    refine signByte host heaps stack stackTaken small now (by simp) (by simp; omega) ?_
      (same.trans u1) u13 fun u g heap b cap now => ?_
    · exact ⟨j + 6 - ((low ++ [top]).length + 1), by
        rwa [Nat.sub_add_cancel (by simp; omega)]⟩
    refine heightEnd host heaps stack stackTaken (by simp) (by simp; omega) now
      fun u g heap now => next u g heap ?_
    rw [script]
    exact { now with since := now.since.less (by simp; omega) }

end BtcLean.Impl.ISA.X86.Chain.ContextBlock

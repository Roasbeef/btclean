import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Decode.BlockDecode

/-!
  # btcd reads every valid block

  btcd's block reader returns an error for transactions without inputs. The block rules reject such
  a transaction, too. So the reader never returns an error for the bytes of a valid block.

  Checked claims:

  * `inputs_of_check`: the transactions of a block that passes `CheckBlock` have inputs.
  * `leads_validBlock`: if the bytes start with such a block, the function returns no error and the
    block is in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize (Codec)
open BtcLean.Consensus (checkBlockRule checkBlockRule_check_iff)
open Wide Go

/-- The transactions of a block that passes `CheckBlock` have inputs. -/
theorem inputs_of_check {b : BtcLean.Block} (ok : checkBlockRule.check b = true) :
    ∀ tx ∈ b.txs.val, slots tx ≠ [] := fun tx mem none => by
  have some : tx.body.inputs.val ≠ [] :=
    (((checkBlockRule_check_iff b).mp ok).2.2.2.1 tx mem).1
  rw [← slots_inputs, none] at some
  exact some rfl

/-- If the bytes start with a block that passes `CheckBlock`, btcd's `MsgBlock.BtcDecode` returns no
error and the block is in memory. -/
theorem leads_validBlock {G : Program} {S : Given} {r pool : Nat → Word} {m : Memory} {cost : Nat}
    {bs rest : List UInt8} {b : BtcLean.Block} (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m (blockRanges r) [] (blockDepth G + 296) cost)
    (buffer : BufferAt G S m (r 12) bs) (short : bs.length ≤ 4000000)
    (budget : blockCost G bs.length ≤ cost) (found : Codec.decode bs = some (b, rest))
    (ok : checkBlockRule.check b = true) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase, r, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m⟩ (blockRanges r) cost fun q heap =>
        q 10 = 0#64 ∧ ∃ N, BlockAt G (S.keep heap ((r 10, 128) :: N)) (r 10) b ∧
          BlockFilled G S m heap (r 10) (r 12) b.header b.txs.val rest N) := by
  refine (leads_blockDecode lib args jumps code ready buffer short budget).mono fun t back =>
    back.imp fun q heap result => ?_
  rcases result with ⟨fine, b', rest', N, found', _, made, filled⟩ | ⟨_, none⟩
  · rw [found] at found'
    cases found'
    exact ⟨fine, N, made, filled⟩
  · obtain ⟨tx, mem, empty⟩ := none b rest found
    exact absurd empty (inputs_of_check ok tx mem)

end BtcLean.Impl.ISA.RV64.Decode

import BtcLean.Impl.ISA.RV64.Decode.BlockArena
import BtcLean.Impl.ISA.RV64.Decode.BlockHeader
import BtcLean.Impl.ISA.RV64.Decode.BlockOpen
import BtcLean.Impl.ISA.RV64.Decode.BlockParts
import BtcLean.Impl.ISA.RV64.Decode.BlockRounds

/-!
  # btcd's block reader

  Checked claims:

  * `leads_blockDecode`: btcd's `MsgBlock.BtcDecode` returns no error exactly if the Lean decoder
    reads a block in which every transaction has inputs. Then the structure in memory is this block.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {m : Memory} {cost : Nat}
  {bs : List UInt8}

/-- The result of the block reader for the bytes `bs`. -/
inductive BlockResult (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (bs : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The function returns no error and the block. -/
  | read (fine : q 10 = 0#64) (b : BtcLean.Block) (rest : List UInt8) (N : List (Word × Nat))
    (found : Codec.decode bs = some (b, rest)) (some : ∀ tx ∈ b.txs.val, slots tx ≠ [])
    (made : BlockAt G (S.keep heap ((r 10, 128) :: N)) (r 10) b)
    (filled : BlockFilled G S m heap (r 10) (r 12) b.header b.txs.val rest N)
  /-- The function returns an error. The bytes do not encode a block in which every transaction has
  inputs. -/
  | refused (bad : q 10 ≠ 0#64) (none : ∀ (b : BtcLean.Block) rest,
      Codec.decode bs = some (b, rest) → ∃ tx ∈ b.txs.val, slots tx = [])

/-- The heap that the block reader can take for `n` bytes. -/
def blockCost (G : Program) (n : Nat) : Nat :=
  climb G 0 + 9 * (n * G.fee) + 66 * n + 30 * G.fee + 16

/-- btcd's `MsgBlock.BtcDecode` returns no error exactly if the Lean decoder reads a block in which
every transaction has inputs. Then the structure in memory is this block. -/
theorem leads_blockDecode (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m (blockRanges r) [] (blockDepth G + 296) cost)
    (buffer : BufferAt G S m (r 12) bs) (short : bs.length ≤ 4000000)
    (budget : blockCost G bs.length ≤ cost) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase, r, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m⟩ (blockRanges r) cost
        (BlockResult G S r m bs)) := by
  unfold blockCost at budget
  refine leads_blockOpen lib args jumps code ready (by omega) buffer ?_
  intro p k heap u state paid u2 u27 u5 u6
  refine leads_blockHeader lib args ready state (by omega) u2 u27 u5 u6
    (fun no q heap bad => .refused bad fun b rest found => ?_) ?_
  · obtain ⟨_, _, _, one, _⟩ := parts_of_block found
    rw [no] at one
    cases one
  intro h t heap u one state header u2 u27
  have less : t.length ≤ bs.length := by
    rw [Codec.decode_canonical _ _ _ one, List.length_append]
    omega
  refine leads_blockCount lib args ready state (by omega) (by omega) u2 u27
    (fun no q heap bad => .refused bad fun b rest found => ?_) ?_
  · obtain ⟨t', n, l, one', two, three⟩ := parts_of_block found
    rw [one] at one'
    cases one'
    exact absurd three (no n l _ rest two)
  intro n l heap u two enough state same count u2 u27
  have fewer := count_takes two
  refine leads_blockArena lib args ready state (header.same fun x hit => same x
    ((by region : Part (r 10, 104) (r 10, 128)) x hit)) count (by omega) (by omega) ?_ u2 u27 ?_
  · have all : l.length * G.fee ≤ bs.length * G.fee := Nat.mul_le_mul_right _ (by omega)
    have each : 10 * (n.toNat * G.fee) ≤ l.length * G.fee := by
      rw [← Nat.mul_assoc, Nat.mul_comm 10]
      exact Nat.mul_le_mul_right _ enough
    unfold blockBudget
    omega
  intro q heap a d s k q2 q27 q7 q6 loop
  refine Leads.mono (leads_blockRounds (out := BlockResult G S r m bs) lib args ready n.toNat [] s
    [] k cost heap m _ [] l q loop (Nat.zero_add _) q2 q27 q7 q6
      (fun none q heap bad => .refused bad fun b rest found => ?_) ?_) fun _ => Gave.returned
  · obtain ⟨t', n', l', one', two', three⟩ := parts_of_block found
    rw [one] at one'
    cases one'
    rw [two] at two'
    cases two'
    exact none _ _ three
  · intro ys rest q heap N three some q10 filled
    obtain ⟨b, found, rfl, rfl⟩ := block_of_parts one two three
    exact .read q10 b rest N found some (filled.made b rfl rfl) filled

end BtcLean.Impl.ISA.RV64.Decode

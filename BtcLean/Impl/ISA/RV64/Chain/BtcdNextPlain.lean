import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.NextDone

/-!
  # btcd's script tokenizer on RV64: opcodes without data

  Checked claims:
  * `leads_nextPlain`: the tokenizer moves behind the opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off : Nat} {script tail : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdRV64TokenNextBase, u, start⟩
  [(u 2 + 8#64, 8), (u 10, 88)] (2 * G.fee) (NextOut G start (u 10) d cap off script)

set_option maxRecDepth 65536 in
/-- An opcode without data. -/
theorem leads_nextPlain (rt : Runtime G) (lib : TokenLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (state : NextState G S u start d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551512#64) (thread' : r 27 = G.thread)
    (at5 : r 5 = opcodeRecord op) (at6 : r 6 = BitVec.ofNat 64 off) (at10 : r 10 = u 10)
    (small : script.length < 2 ^ 31) (here : script.drop off = op :: tail) (plain : Plain op) :
    Leads G.p G.lib ⟨0x2daf40#64, r, m⟩ Done := by
  have barrier := rt.flag
  obtain ⟨now, frame, spill, cells, away, far, back, link, thread, ptr, len, space, off', err⟩ :=
    state
  have still := now.world.still
  have skirts := now.skirts
  have moved : BitVec.ofNat 64 off + 1#64 =
      BitVec.ofNat 64 (off + (⟨op, []⟩ : Script.Token).byteSize) := by
    have zero : Script.Token.lengthFieldSize op = 0 :=
      field_zero (by unfold Plain at plain; omega)
    rw [Script.Token.byteSize, zero]
    exact (BitVec.ofNat_add ..).symm
  go_run
  refine leads_branch (fun _ => ?_) (fun _ => ?_)
  · go_run
    go_return
    next_token (read_plain plain) moved
    exact .none (by simp only [readMemory]) (by simp only [readMemory])
  · go_run
    go_call lib.barrier3 _ _ _ with q heap ⟨kept, own, spot⟩
    have aside := Now.scratch_away now spot
    replace now := now.scratch spot
    go_run
    go_return
    next_token (read_plain plain) moved
    exact .none (by simp only [readMemory]) (by simp only [readMemory])

end BtcLean.Impl.ISA.RV64.Chain

import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.NextDone

/-!
  # btcd's script tokenizer on RV64: errors

  Checked claims:
  * `leads_nextFail1`, `leads_nextFail2`, `leads_nextFail3`: the function stores an error and
    returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

/-- From `pc` on, the function stores an error and returns false. -/
def NextFail (pc : Word) : Prop :=
  ∀ {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word} {cap off : Nat}
    {script : List UInt8} {op : UInt8},
    Runtime G → TokenLibrary G → OpcodeRecords G S → Linked G.p BtcdJumpsRV64.image m →
    Linked G.p BtcdSigOpsRV64.image m → NextState G S u start d cap script.length off m →
    r 2 = u 2 + 18446744073709551512#64 → r 27 = G.thread → r 5 = opcodeRecord op →
    readLE m (u 2 + 8#64) 8 = u 10 → script.drop off ≠ [] →
    (∀ op tail, script.drop off = op :: tail → Script.Token.read op tail = none) →
    Leads G.p G.lib ⟨pc, r, m⟩ (Returned G ⟨btcdRV64TokenNextBase, u, start⟩
      [(u 2 + 8#64, 8), (u 10, 88)] (2 * G.fee) (NextOut G start (u 10) d cap off script))

set_option hygiene false in
/-- Prove one copy of this code. The two sides of the write barrier meet at the address. -/
local macro "next_fail " at_:num : tactic => `(tactic| (
    intro G S u r start m d cap off script op rt lib table jumps code state top thread' at5 self
      some none
    have barrier := rt.flag
    have named := table.name op
    have own := table.own.part (opcodeRecord_part op)
    have shown : Shown G.p.readable 8 (opcodeRecord op, 32) := table.record op
    have own' : Within S.I (0x51b880#64, 48) := table.error.own
    have size : readLE S.start 0x51b880#64 8 = 24#64 := table.error.read 0 8 24 (by decide)
    obtain ⟨now, frame, spill, cells, away, far, back, link, thread, ptr, len, space, off', err⟩ :=
      state
    have still := now.world.still
    have skirts := now.skirts
    go_run
    go_call lib.concat4 _ _ _ with q heap ⟨few, fresh, text⟩
    · unfold Named; decide
    · unfold Named; decide
    · unfold Named; decide
    go_run
    go_call rt.convT _ _ _ 24 8 with v heap ⟨new, obj, _⟩
    go_run
    go_meet $at_ [6 ↦ u 10, 10 ↦ v 10] with w heap
    go_run
    go_return
    refine .inl ⟨by tx_fact, none, iff_of_false ?_ some⟩
    simp only [readMemory]
    decide))

set_option maxRecDepth 65536 in
/-- The push needs more bytes than the script has. -/
theorem leads_nextFail1 : NextFail 0x2d8b86#64 := by next_fail 0x2d8bf4

set_option maxRecDepth 65536 in
/-- The data behind a length field is too short. -/
theorem leads_nextFail2 : NextFail 0x2d8cc6#64 := by next_fail 0x2d8d34

set_option maxRecDepth 65536 in
/-- The length field is too short. -/
theorem leads_nextFail3 : NextFail 0x2d8e04#64 := by next_fail 0x2d8e72

end BtcLean.Impl.ISA.RV64.Chain

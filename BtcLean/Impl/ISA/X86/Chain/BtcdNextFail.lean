import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.NextDone

/-!
  # btcd's script tokenizer on x86-64: errors

  Checked claims:
  * `leads_nextFail1`, `leads_nextFail2`, `leads_nextFail3`: the function stores an error and
    returns false.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- From `pc` on, the function stores an error and returns false. -/
def NextFail (pc : Word) : Prop :=
  ∀ {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags} {d fs : Word}
    {cap off : Nat} {script : List UInt8} {op : UInt8},
    Runtime G → TokenLibrary G → OpcodeRecords G S →
    Ready G S u start [(u 4 + 8#64, 8), (u 0, 88)] [] (G.deep + 120) (2 * G.fee) →
    Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8) →
    Owned (reads G.p) (writes G.p) 8 (u 0, 88) →
    NextState G S u start d cap script.length off r m →
    r 2 = 0xfc3ce0#64 → r 3 = BitVec.ofNat 64 (32 * op.toNat) →
    readLE m (u 4 + 8#64) 8 = u 0 → script.drop off ≠ [] →
    (∀ op tail, script.drop off = op :: tail → Script.Token.read op tail = none) →
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ (Returned G ⟨btcdAMD64TokenNextBase, u, f₀, start, fs⟩
      [(u 4 + 8#64, 8), (u 0, 88)] (2 * G.fee) (NextOut G start (u 0) d cap off script))

set_option hygiene false in
/-- Prove one copy of this code. The two sides of the write barrier meet at the address. -/
local macro "next_fail " at_:num : tactic => `(tactic| (
    intro G S u r start m f f₀ d fs cap off script op rt lib table ready spill cells state at2 at3
      self some none
    have barrier := rt.flag
    have named := table.name op
    have own := table.own.part (opcodeRecord_part op)
    have shown : Shown (reads G.p) 8 (opcodeRecord op, 32) := table.record op
    have own' : Within S.I (0xa4ff80#64, 48) := table.error.own
    have size : readLE S.start 0xa4ff80#64 8 = 24#64 := table.error.read 0 8 24 (by decide)
    rw [opcodeRecord] at own shown
    simp only [opcodeRecord, BitVec.add_assoc, BitVec.reduceAdd] at named
    obtain ⟨now, code, mid, ptr, len, space, off', err⟩ := state
    xgo_resume 112
    xgo_run
    xgo_call lib.concat4 _ _ _ _ _ with q heap ⟨few, fresh, text⟩
    · unfold Named; decide
    · unfold Named; decide
    · unfold Named; decide
    xgo_run
    xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, obj, _⟩
    xgo_run
    xgo_meet $at_ [12 ↦ u 0, 0 ↦ v 0] with w heap
    xgo_run
    xgo_return
    refine .inl ⟨by xtx_fact, none, iff_of_false ?_ some⟩
    simp only [readMemory]
    decide))

set_option maxRecDepth 65536 in
/-- The push needs more bytes than the script has. -/
theorem leads_nextFail1 : NextFail 0x7a2fb2#64 := by next_fail 0x7a3038

set_option maxRecDepth 65536 in
/-- The data behind a length field is too short. -/
theorem leads_nextFail2 : NextFail 0x7a3114#64 := by next_fail 0x7a319a

set_option maxRecDepth 65536 in
/-- The length field is too short. -/
theorem leads_nextFail3 : NextFail 0x7a327f#64 := by next_fail 0x7a3305

end BtcLean.Impl.ISA.X86.Chain

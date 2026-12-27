import BtcLean.Impl.ISA.X86.Chain.Go.Tactic
import BtcLean.Impl.ISA.X86.Chain.NextDone

/-!
  # btcd's script tokenizer on x86-64: opcodes without data

  Checked claims:
  * `leads_nextPlain`: the tokenizer moves behind the opcode.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags}
  {d fs : Word} {cap off : Nat} {script tail : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdAMD64TokenNextBase, u, f₀, start, fs⟩
  [(u 4 + 8#64, 8), (u 0, 88)] (2 * G.fee) (NextOut G start (u 0) d cap off script)

set_option maxRecDepth 65536 in
/-- An opcode without data. -/
theorem leads_nextPlain (rt : Runtime G)
    (ready : Ready G S u start [(u 4 + 8#64, 8), (u 0, 88)] [] (G.deep + 120) (2 * G.fee))
    (cells : Owned (reads G.p) (writes G.p) 8 (u 0, 88))
    (state : NextState G S u start d cap script.length off r m)
    (at0 : r 0 = u 0) (at7 : r 7 = opcodeRecord op) (at13 : r 13 = BitVec.ofNat 64 off)
    (small : script.length < 2 ^ 31) (here : script.drop off = op :: tail) (plain : Plain op) :
    Leads G.p G.lib ⟨0x79fea8#64, r, f, m, fs⟩ Done := by
  have barrier := rt.flag
  obtain ⟨now, code, mid, ptr, len, space, off', err⟩ := state
  have moved : (BitVec.ofNat 64 off + 1#64).setWidth 32 =
      BitVec.ofNat 32 (off + (⟨op, []⟩ : Script.Token).byteSize) := by
    have zero : Script.Token.lengthFieldSize op = 0 :=
      field_zero (by unfold Plain at plain; omega)
    rw [Script.Token.byteSize, zero]
    exact (congrArg _ (BitVec.ofNat_add ..).symm).trans (narrow_ofNat _)
  xgo_resume 112
  xgo_run
  refine leads_branch (fun _ => ?_) (fun _ => ?_)
  · xgo_run
    xgo_return
    xnext_token (read_plain plain) moved
    exact .none (by simp only [readMemory]) (by simp only [readMemory])
  · xgo_run
    xgo_call rt.barrier3 _ _ _ _ _ with q heap ⟨kept, own, spot⟩
    have aside := Now.scratch_away now spot
    replace now := now.scratch spot
    xgo_run
    xgo_return
    xnext_token (read_plain plain) moved
    exact .none (by simp only [readMemory]) (by simp only [readMemory])

end BtcLean.Impl.ISA.X86.Chain

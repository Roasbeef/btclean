import BtcLean.Impl.ISA.RV64.Chain.CountState
import BtcLean.Impl.ISA.X86.Chain.BtcdTokenNext
import BtcLean.Impl.ISA.X86.Chain.CountState
import BtcLean.Impl.ISA.X86.Chain.Go.Compare
import BtcLean.Impl.ISA.X86.Chain.SigOpBytes
import BtcLean.Script.SigOps.Count

/-!
  # btcd's count of the signature operations of a script on x86-64

  Checked claims:
  * `leads_countLoop`: the loop adds the count of the rest of the script.
  * `leads_countScript`: the function `countSigOpsV0` returns the count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt Text)
open BtcLean.Impl.ISA.RV64.Chain (token_fits refill)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go
open BlockRules (adds_one adds_none adds_most adds_keys)

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags}
  {d fs : Word} {accurate : Bool} {cap off c n : Nat} {script : List UInt8} {previous : UInt8}

set_option hygiene false in
/-- The loop goes on behind this opcode. -/
local macro "next_opcode" : tactic => `(tactic|
  exact ih ⟨now, code, by xgo_midway, flag, at'⟩ (by xtx_fact) (by xtx_fact)
    (.trans (congrArg (fun x => (x.setWidth 8).setWidth 64)
      (by xtx_fact : _ = BitVec.ofNat 64 op.toNat)) same) (by omega) (by omega))

set_option maxRecDepth 65536 in
/-- The loop has counted `c` operations and stands behind the opcode `previous`. -/
theorem leads_countLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [] (G.deep + 248) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (state : CountState G S u start d accurate cap script.length off r m)
    (at0 : r 0 = BitVec.ofNat 64 c) (at2 : r 2 = u 4 + 18446744073709551520#64)
    (at1 : ((r 1).setWidth 8).setWidth 64 = BitVec.ofNat 64 previous.toNat)
    (text : Text G.base S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x7996cc#64, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CountScriptBase, u, f₀, start, fs⟩
      [(u 4 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 0 = BitVec.ofNat 64 (c + sigOpCountFrom accurate previous (script.drop off))) := by
  induction n generalizing r f m off c previous with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, code, mid, precise, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  xgo_resume 120
  xgo_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 1
    (Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551512#64) (BitVec.ofNat 64 c))
    (u 4 + 18446744073709551511#64) (((r 1).setWidth 8).setWidth 64))
    (u 4 + 18446744073709551488#64) 0x7996dd#64) (by region)).room
  xgo_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, -⟩ | ⟨yes, op, tail, tok, rest, here, read, at', record, room, -⟩
  · have zero : sigOpCountFrom accurate previous (script.drop off) = 0 := by
      match eq : script.drop off with
      | [] => rw [sigOpCountFrom]
      | op :: tail => exact sigOpCountFrom_of_read_none (none op tail eq)
    rw [zero, Nat.add_zero]
    xgo_run
    xgo_return
  · have shown := table.first op
    have part : Part (opcodeRecord op, 1) (opcodeRecord op, 32) := .head (by decide)
    have own : Within S.I (opcodeRecord op, 1) := table.own.part (part.trans (opcodeRecord_part op))
    have value := table.byte op
    have lt := op.toNat_lt
    have same : ((BitVec.ofNat 64 op.toNat).setWidth 8).setWidth 64 = BitVec.ofNat 64 op.toNat :=
      low_same lt (by omega)
    replace now := refill now before room
    have fits := token_fits here read
    have behind : script.drop (off + tok.byteSize) = rest := by
      rw [← List.drop_drop, here]
      exact ((Token.read_consumes read).2.2.1).symm
    have progress : rest.length < tail.length + 1 := Token.read_progress read
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    rw [here, sigOpCountFrom_of_read_some read, ← behind, ← Nat.add_assoc]
    xgo_run
    rw [same]
    have flag : readLE heap (u 4 + 32#64) 1 = if accurate then 1#64 else 0#64 := by
      simp only [readMemory]
    by_cases single : isCheckSigOpcode op = true
    · rw [ite_eq_right (by rw [single_byte, single]; decide), adds_one single]
      xgo_run 108
      next_opcode
    rw [Bool.not_eq_true] at single
    rw [ite_eq_left ((single_byte op).mpr single)]
    xgo_run
    by_cases multi : isCheckMultiSigOpcode op = true
    · rw [ite_eq_right (by rw [multi_byte, multi]; decide)]
      cases accurate with
      | false =>
        rw [adds_most single multi (.inl rfl)]
        xgo_run 108
        next_opcode
      | true =>
        xgo_run
        rw [at1]
        by_cases keys : 0x51 ≤ previous.toNat ∧ previous.toNat ≤ 0x60
        · rw [ite_eq_right ((keys_byte previous).not.mpr (not_not_intro keys)),
            adds_keys single multi keys]
          xgo_run 108
          rw [keys_sum previous keys, ← BitVec.ofNat_add, Nat.add_comm _ c]
          next_opcode
        · rw [ite_eq_left ((keys_byte previous).mpr keys), adds_most single multi (.inr keys)]
          xgo_run 108
          next_opcode
    · rw [Bool.not_eq_true] at multi
      rw [ite_eq_left ((multi_byte op).mpr multi), adds_none single multi, Nat.add_zero]
      xgo_run 108
      next_opcode

set_option maxRecDepth 65536 in
/-- The script is a slice in RAX, RBX and RCX. DIL says whether the keys of a multisignature
count by their number. -/
theorem leads_countScript (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (code : Linked G.p BtcdSigOpsAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (G.deep + 248) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32))
    (len : r 3 = BitVec.ofNat 64 script.length) (space : r 1 = BitVec.ofNat 64 cap)
    (precise : (r 7).setWidth 8 = if accurate then 1#8 else 0#8)
    (text : Text G.base S (r 0) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64CountScriptBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CountScriptBase, r, f, m, fs⟩
      [(r 4 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 0 = BitVec.ofNat 64 (sigOpCount accurate script)) := by
  xgo_start 120
  xgo_run 108
  have same : sigOpCount accurate script =
      0 + sigOpCountFrom accurate invalidOpcode (script.drop 0) := by
    rw [Nat.zero_add, List.drop_zero, sigOpCount]
  rw [same]
  refine leads_countLoop (n := script.length + 1) (d := r 0) (cap := cap) rt lib table ready args
    ⟨now.stores (by region), code, by xgo_midway, ?_, ?_⟩
    (by xtx_fact) (by xtx_fact) ?_ text small (Nat.zero_le _) roomy big
    (by omega)
  · simp only [readMemory, precise]
    cases accurate <;> rfl
  · constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
    rfl
  · exact .trans (congrArg (fun x => (x.setWidth 8).setWidth 64)
      (by xtx_fact : _ = 4294967295#64)) (by decide)

end BtcLean.Impl.ISA.X86.Chain

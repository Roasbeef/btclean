import BtcLean.Impl.ISA.BlockImages.BtcdScriptAMD64
import BtcLean.Impl.ISA.BlockRules.ScriptKinds
import BtcLean.Impl.ISA.RV64.Chain.BtcdProgramInfo
import BtcLean.Impl.ISA.RV64.Chain.Go.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte
import BtcLean.Impl.ISA.X86.Chain.BtcdCountScript
import BtcLean.Impl.ISA.X86.Chain.BtcdPrecise
import BtcLean.Impl.ISA.X86.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.SigOpBytes
import BtcLean.Script.SigOps.Witness

/-!
  # btcd's count for a witness program on x86-64

  Checked claims:
  * `leads_programInfo`: the function `ExtractWitnessProgramInfo` returns the version and the
    program.
  * `leads_programCount`: the function `getWitnessSigOps` returns the count of the consensus
    rules for the program and the witness.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given ItemAt Rows Text count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (last_row)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {script program : List UInt8}
  {version : Nat}
  {f : Flags} {fs : Word}

/-- The test for the opcode of the version 0. -/
theorem zero_byte (op : UInt8) : (BitVec.ofNat 64 op.toNat).setWidth 8 = 0#8 ↔ op = 0 := by
  have := same_byte op (k := 0) (by decide)
  rw [this, eq_comm, version_zero]

set_option maxRecDepth 65536 in
/-- The script is a witness program. -/
theorem leads_programInfo (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] 0 0)
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (len : r 3 = BitVec.ofNat 64 script.length) (text : Text G.base S (r 0) script)
    (is : witnessProgram? script = some (version, program)) :
    Leads G.p G.lib ⟨btcdAMD64ScriptProgramBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptProgramBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 version ∧ q 3 = r 0 + 2#64 ∧
          q 1 = BitVec.ofNat 64 program.length ∧ q 6 = 0#64) := by
  obtain ⟨op, size, rfl, four, few, number, rest, rfl⟩ := program_parts is
  have first := text.byte
  have second := text.behind.byte
  have shown : Shown (reads G.p) 1 (r 0, 2) := (text.left (xs := [op, size])).shown
  have own : Within S.I (r 0, 2) := (text.left (xs := [op, size])).own
  generalize total : (op :: size :: program).length = n at *
  have tail : n = program.length + 2 := by rw [← total]; rfl
  xgo_leaf
  have skirts := now.skirts
  xgo_run
  rw [ite_eq_left (by have := (size_test (n := n) (by omega)).not.mpr (by omega); omega)]
  xgo_run
  have same : BitVec.ofNat 64 size.toNat = BitVec.ofNat 64 n + 18446744073709551614#64 :=
    ((rest_test four few).mpr rest).symm
  have width : BitVec.ofNat 64 n + 18446744073709551614#64 = BitVec.ofNat 64 program.length := by
    rw [tail]
    bv_omega
  have low := op.toNat_lt
  have low' := size.toNat_lt
  have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 op.toNat)) =
      BitVec.ofNat 64 op.toNat := low_same (by omega) (by omega)
  have wide' : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 size.toNat)) =
      BitVec.ofNat 64 size.toNat := low_same (by omega) (by omega)
  by_cases zero : op = 0
  · have flag := (zero_byte op).mpr zero
    rw [ite_eq_left flag]
    xgo_run
    rw [wide, wide', ite_eq_left same]
    xgo_run
    rw [ite_eq_left flag]
    xgo_run
    xgo_return
    exact ⟨by rw [programVersion, ite_eq_left zero], trivial, width, trivial⟩
  · have number := number.resolve_left zero
    rw [ite_eq_right ((zero_byte op).not.mpr zero)]
    xgo_run
    rw [wide, ite_eq_right ((keys_byte op).not.mpr (not_not_intro number))]
    xgo_run
    rw [wide', ite_eq_left same]
    xgo_run
    rw [ite_eq_right ((zero_byte op).not.mpr zero)]
    xgo_run
    xgo_return
    exact ⟨by rw [keys_sum op number, programVersion, ite_eq_right zero], trivial, width, trivial⟩


set_option maxRecDepth 65536 in
/-- The script is a slice in the first three registers, and the witness in the next three. -/
theorem leads_programCount (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m)
    (code : Linked G.p BtcdScriptAMD64.image m) {witness : WitnessStack}
    (ready : Ready G S r m [(r 4 + 8#64, 48)] [] (G.deep + 296) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (len : r 3 = BitVec.ofNat 64 script.length) (text : Text G.base S (r 0) script)
    (is : witnessProgram? script = some (version, program))
    (count : r 6 = BitVec.ofNat 64 witness.val.length) (few : witness.val.length < 2 ^ 63)
    (items : Rows G.base S 24 (fun a item => ItemAt G.base S a item.val) (r 7) witness.val)
    (short : ∀ item ∈ witness.val, item.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64ScriptProgramCountBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptProgramCountBase, r, f, m, fs⟩ [(r 4 + 8#64, 48)] (2 * G.fee)
        fun q _ => q 0 = BitVec.ofNat 64
          (witnessSigOps version program (witness.val.map (·.val)))) := by
  obtain ⟨op, size, eq, four, most, number, rest, version'⟩ := program_parts is
  have low : version ≤ 16 := version' ▸ version_low number
  have tail : program.length ≤ 40 := by
    rw [eq] at most
    simp only [List.length_cons] at most
    omega
  xgo_start 40
  xgo_run
  xgo_call leads_programInfo with q heap ⟨at10, at11, at12, at14⟩
  xgo_run
  by_cases zero : version = 0
  · subst zero
    rw [ite_eq_left rfl]
    xgo_run
    by_cases key : program.length = 20
    · rw [key, ite_eq_left (by decide)]
      xgo_run
      xgo_return
      simp only [witnessSigOps, key, ↓reduceIte]
    rw [ite_eq_right fun eq => key ((ofNat_same (by omega) (by omega)).mp eq)]
    xgo_run
    by_cases hash : program.length = 32
    · rw [hash, ite_eq_left (by decide)]
      xgo_run
      match last : witness.val.getLast? with
      | none =>
        have empty : witness.val = [] := List.getLast?_eq_none_iff.mp last
        rw [empty, ite_eq_left (by rfl)]
        xgo_run
        xgo_return
        simp only [witnessSigOps, hash, List.map_nil, List.getLast?_nil]
        rfl
      | some item =>
        have any : 0 < witness.val.length := by
          rcases eq' : witness.val with _ | _
          · rw [eq'] at last
            cases last
          · exact Nat.succ_pos _
        have mem : item ∈ witness.val := List.mem_of_getLast? last
        have small := short item mem
        obtain ⟨shown, own, ⟨size', _, cap, space, roomy, big⟩, text'⟩ := last_row items last
        rw [ite_eq_right (count_ne_zero few any)]
        have answer : witnessSigOps 0 program (witness.val.map (·.val)) =
            sigOpCount true item.val := by
          simp only [witnessSigOps, hash, List.getLast?_map, last]
          rfl
        rw [answer]
        have spot : r 7 + ((BitVec.ofNat 64 witness.val.length +
            BitVec.ofNat 64 witness.val.length <<< 1) <<< 3 + 18446744073709551592#64) =
              r 7 + BitVec.ofNat 64 (24 * (witness.val.length - 1)) := by
          rw [shift_left _ 1, ← BitVec.ofNat_add, shift_left _ 3,
            show (witness.val.length + witness.val.length * 2 ^ 1) * 2 ^ 3 =
              24 * (witness.val.length - 1) + 24 by omega, BitVec.ofNat_add, BitVec.add_assoc,
            show (BitVec.ofNat 64 24 : Word) + 18446744073709551592#64 = 0#64 by decide,
            BitVec.add_zero]
        replace shown : Shown (reads G.p) 8 _ := shown
        rw [← spot] at shown own space size' text'
        clear spot
        xgo_run 79
        generalize BitVec.ofNat 64 witness.val.length +
          BitVec.ofNat 64 witness.val.length <<< 1 = k at *
        xgo_run 94
        xgo_run
        xgo_call leads_countScript (accurate := true) (cap := cap) rt lib table
          with q' heap' counted
        xgo_run
        xgo_return
    · rw [ite_eq_right fun eq => hash ((ofNat_same (by omega) (by omega)).mp eq)]
      xgo_run
      xgo_return
      simp only [witnessSigOps, key, hash, ↓reduceIte]
  · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    have none : witnessSigOps version program (witness.val.map (·.val)) = 0 := ite_eq_right zero
    rw [none]
    xgo_run
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · xgo_run
      xgo_return
    · xgo_run
      xgo_return

end BtcLean.Impl.ISA.X86.Chain

import BtcLean.Impl.ISA.BlockImages.BtcdScriptRV64
import BtcLean.Impl.ISA.BlockRules.ScriptKinds
import BtcLean.Impl.ISA.RV64.Chain.BtcdCountScript
import BtcLean.Impl.ISA.RV64.Chain.Go.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte
import BtcLean.Script.SigOps.Witness

/-!
  # btcd's count for a witness program on RV64

  Checked claims:
  * `leads_programInfo`: the function `ExtractWitnessProgramInfo` returns the version and the
    program.
  * `leads_programCount`: the function `getWitnessSigOps` returns the count of the consensus
    rules for the program and the witness.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {script program : List UInt8}
  {version : Nat}

set_option maxRecDepth 65536 in
/-- The script is a witness program. -/
theorem leads_programInfo (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] 0 0)
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (len : r 11 = BitVec.ofNat 64 script.length) (text : Text G S (r 10) script)
    (is : witnessProgram? script = some (version, program)) :
    Leads G.p G.lib ⟨btcdRV64ScriptProgramBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptProgramBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 version ∧ q 11 = r 10 + 2#64 ∧
          q 12 = BitVec.ofNat 64 program.length ∧ q 14 = 0#64) := by
  obtain ⟨op, size, rfl, four, few, number, rest, rfl⟩ := program_parts is
  have first := text.byte
  have second := text.behind.byte
  have shown : Shown G.p.readable 1 (r 10, 2) := (text.left (xs := [op, size])).shown
  have own : Within S.I (r 10, 2) := (text.left (xs := [op, size])).own
  generalize total : (op :: size :: program).length = n at *
  have tail : n = program.length + 2 := by rw [← total]; rfl
  go_leaf
  have skirts := now.skirts
  go_run
  rw [ite_eq_left (by have := (size_test (n := n) (by omega)).not.mpr (by omega); omega)]
  go_run
  have same : BitVec.ofNat 64 size.toNat = BitVec.ofNat 64 n + 18446744073709551614#64 :=
    ((rest_test four few).mpr rest).symm
  have width : BitVec.ofNat 64 n + 18446744073709551614#64 = BitVec.ofNat 64 program.length := by
    rw [tail]
    bv_omega
  by_cases zero : op = 0
  · have flag := (version_zero op).mpr zero
    rw [ite_eq_left flag]
    go_run
    rw [ite_eq_left same]
    go_run
    rw [ite_eq_left flag]
    go_run
    go_return
    exact ⟨by rw [programVersion, ite_eq_left zero], trivial, width, trivial⟩
  · have number := number.resolve_left zero
    rw [ite_eq_right ((version_zero op).not.mpr zero)]
    go_run
    rw [ite_eq_right ((keys_test op).not.mpr (not_not_intro number))]
    go_run
    rw [ite_eq_left same]
    go_run
    rw [ite_eq_right ((version_zero op).not.mpr zero)]
    go_run
    go_return
    exact ⟨by rw [keys_value op number, programVersion, ite_eq_right zero], trivial, width, trivial⟩

/-- The last of several elements in an array. -/
theorem last_row {α : Type} {P : Word → α → Prop} {a : Word} {xs : List α} {k : Nat} {x : α}
    (rows : Rows G S k P a xs) (is : xs.getLast? = some x) :
    Shown G.p.readable 8 (a + BitVec.ofNat 64 (k * (xs.length - 1)), k) ∧
      Within S.I (a + BitVec.ofNat 64 (k * (xs.length - 1)), k) ∧
        P (a + BitVec.ofNat 64 (k * (xs.length - 1))) x := by
  have any : xs ≠ [] := by
    rintro rfl
    cases is
  have count := List.length_pos_iff.mpr any
  have := rows.at_ (i := xs.length - 1) (by omega)
  rw [List.getLast?_eq_getLast_of_ne_nil any, List.getLast_eq_getElem] at is
  rwa [Option.some.inj is] at this

set_option maxRecDepth 65536 in
/-- The script is a slice in the first three registers, and the witness in the next three. -/
theorem leads_programCount (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m) {witness : WitnessStack}
    (ready : Ready G S r m [(r 2 + 8#64, 48)] [] (G.deep + 264) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (len : r 11 = BitVec.ofNat 64 script.length) (text : Text G S (r 10) script)
    (is : witnessProgram? script = some (version, program))
    (count : r 14 = BitVec.ofNat 64 witness.val.length) (few : witness.val.length < 2 ^ 63)
    (items : Rows G S 24 (fun a item => ItemAt G S a item.val) (r 13) witness.val)
    (short : ∀ item ∈ witness.val, item.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64ScriptProgramCountBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptProgramCountBase, r, m⟩ [(r 2 + 8#64, 48)] (2 * G.fee) fun q _ =>
        q 10 = BitVec.ofNat 64 (witnessSigOps version program (witness.val.map (·.val)))) := by
  obtain ⟨op, size, eq, four, most, number, rest, version'⟩ := program_parts is
  have low : version ≤ 16 := version' ▸ version_low number
  have tail : program.length ≤ 40 := by
    rw [eq] at most
    simp only [List.length_cons] at most
    omega
  go_start 40
  go_run
  go_call leads_programInfo with q heap ⟨at10, at11, at12, at14⟩
  go_run
  by_cases zero : version = 0
  · subst zero
    rw [ite_eq_left rfl]
    go_run
    by_cases key : program.length = 20
    · rw [key, ite_eq_left (by decide)]
      go_run
      go_return
      simp only [witnessSigOps, key, ↓reduceIte]
    rw [ite_eq_right (length_off (k := 20) (by decide) (by omega) (by omega) key)]
    go_run
    by_cases hash : program.length = 32
    · rw [hash, ite_eq_left (by decide)]
      go_run
      match last : witness.val.getLast? with
      | none =>
        have empty : witness.val = [] := List.getLast?_eq_none_iff.mp last
        rw [empty, ite_eq_left (by rfl)]
        go_run
        go_return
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
        have spot : 24#64 * BitVec.ofNat 64 witness.val.length +
            (18446744073709551592#64 + r 13) =
              r 13 + BitVec.ofNat 64 (24 * (witness.val.length - 1)) := by
          obtain ⟨k, eq'⟩ : ∃ k, witness.val.length = k + 1 := ⟨_, (Nat.sub_add_cancel any).symm⟩
          rw [eq', Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.mul_add]
          bv_omega
        go_run 102
        rw [spot]
        generalize r 13 + BitVec.ofNat 64 (24 * (witness.val.length - 1)) = a at *
        go_run
        go_call leads_countScript (accurate := true) (cap := cap) rt lib table with q heap counted
        go_run
        go_return
    · rw [ite_eq_right (length_off (k := 32) (by decide) (by omega) (by omega) hash)]
      go_run
      go_return
      simp only [witnessSigOps, key, hash, ↓reduceIte]
  · rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
    have none : witnessSigOps version program (witness.val.map (·.val)) = 0 := ite_eq_right zero
    rw [none]
    go_run
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · go_run
      go_return
    · go_run
      go_return

end BtcLean.Impl.ISA.RV64.Chain

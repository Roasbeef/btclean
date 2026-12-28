import BtcLean.Impl.ISA.RV64.Chain.BtcdNestedCount

/-!
  # btcd's count for the witness of an input on RV64

  Checked claims:
  * `leads_witnessCount`: the function `GetWitnessSigOpCount` returns the count of the consensus
    rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cap : Nat}
  {script key : List UInt8} {flags : Flags} {witness : WitnessStack}

/-- A witness program counts its own operations. -/
theorem witness_own {version : Nat} {program : List UInt8} (on : flags.witness = true)
    (is : witnessProgram? key = some (version, program)) (items : List (List UInt8)) :
    countWitnessSigOps flags script key items = witnessSigOps version program items := by
  rw [countWitnessSigOps, is]
  simp only [on, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 65536 in
/-- The signature script is a slice in the first three registers, the script of the output in the
next three, and the witness in the last three. -/
theorem leads_witnessCount (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m) (on : flags.witness = true)
    (ready : Ready G S r m [(r 2 + 8#64, 72)] [] (G.deep + 408) (6 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (given : WitnessArgs G S r script key cap witness) :
    Leads G.p G.lib ⟨btcdRV64ScriptWitnessCountBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptWitnessCountBase, r, m⟩ [(r 2 + 8#64, 72)] (6 * G.fee) fun q _ =>
        q 10 = BitVec.ofNat 64
          (countWitnessSigOps flags script key (witness.val.map (·.val)))) := by
  have nested := @leads_nestedCount
  have len' := given.len'
  have small' := given.small'
  have count := given.count
  have few := given.few
  have items := given.items
  have short := given.short
  go_start 56
  have skirts := now.skirts
  go_run 72
  refine leads_name (WitnessCountState G S r m) ⟨jumps, tokens, code, now.stores (by region), frame,
    args, by simp only [readMemory], link, thread⟩ fun mid state => ?_
  clear jumps tokens code now
  have kept := state
  obtain ⟨jumps, tokens, code, now, -, -, back, -, -⟩ := state
  have still := now.world.still
  go_run
  by_cases fits : 4 ≤ key.length ∧ key.length ≤ 42
  · rw [ite_eq_right ((size_test (by omega)).not.mpr (not_not_intro fits))]
    obtain ⟨a, b, shown, own, first, second, test⟩ := program_bytes given.text' fits.1 fits.2
    go_run
    cases is : witnessProgram? key with
    | none =>
      have other (x : Nat → Word) (top : x 2 = r 2 + 18446744073709551560#64)
          (thread' : x 27 = G.thread) (at8 : x 8 = r 8) (at10 : x 10 = r 10) (at11 : x 11 = r 11)
          (at12 : x 12 = r 12) (at13 : x 13 = r 13)
          (at14 : x 14 = BitVec.ofNat 64 key.length) (at16 : x 16 = r 16)
          (at17 : x 17 = BitVec.ofNat 64 witness.val.length) :=
        nested (flags := flags) rt lib table on given kept is top thread' at8 at10
          at11 at12 at13 at14 at16 at17
      rw [is] at test
      replace test := test.not.mp Bool.false_ne_true
      refine leads_branch (fun zero => ?_) fun zero => ?_
      · go_run
        rw [ite_eq_right fun same => test ⟨.inl zero, same⟩]
        apply other <;> tx_fact
      · go_run
        refine leads_branch (fun _ => ?_) fun low => ?_
        · apply other <;> tx_fact
        · go_run
          rw [ite_eq_right fun same => test ⟨.inr low, same⟩]
          apply other <;> tx_fact
    | some pair =>
      obtain ⟨version, program⟩ := pair
      rw [is] at test
      obtain ⟨number, same⟩ := test.mp rfl
      rw [witness_own on is]
      have finish (x : Nat → Word) (top : x 2 = r 2 + 18446744073709551560#64)
          (thread' : x 27 = G.thread) (at13 : x 13 = r 13)
          (at14 : x 14 = BitVec.ofNat 64 key.length) (at16 : x 16 = r 16)
          (at17 : x 17 = BitVec.ofNat 64 witness.val.length) :
          Leads G.p G.lib ⟨0x2d6e30#64, x, mid⟩ (Returned G
            ⟨btcdRV64ScriptWitnessCountBase, r, m⟩ [(r 2 + 8#64, 72)] (6 * G.fee)
            fun q _ => q 10 = BitVec.ofNat 64
              (witnessSigOps version program (witness.val.map (·.val)))) := by
        have text' := given.text'
        go_run
        go_call leads_programCount (script := key) rt lib table with q' heap' counted
        go_run
        go_return
      refine leads_branch (fun zero => ?_) fun zero => ?_
      · go_run
        rw [ite_eq_left same]
        apply finish <;> tx_fact
      · go_run
        rw [ite_eq_right (number.resolve_left zero)]
        go_run
        rw [ite_eq_left same]
        apply finish <;> tx_fact
  · rw [ite_eq_left ((size_test (by omega)).mpr fits)]
    refine nested rt lib table on given kept (program_size fits) (by tx_fact) (by tx_fact)
      (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
      (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain

import BtcLean.Impl.ISA.RV64.Chain.BtcdWitnessCount
import BtcLean.Impl.ISA.X86.Chain.BtcdPrecise
import BtcLean.Impl.ISA.X86.Chain.BtcdProgramInfo

/-!
  # btcd's count for the witness of an input on x86-64

  Checked claims:
  * `leads_witnessCount`: the function `GetWitnessSigOpCount` returns the count of the consensus
    rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given ItemAt Now Rows Text count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (witness_last witness_other witness_own witness_plain)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cap : Nat}
  {script key : List UInt8} {flags : BtcLean.Script.Flags} {witness : WitnessStack}
  {f : Flags} {fs : Word}

/-- The compiled test for the opcodes of the numbers from 1 to 16 subtracts in 32 bits. -/
theorem version_test32 (a : UInt8) :
    15 < (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 a.toNat)) + 4294967215#32))).toNat ↔
        ¬(0x51 ≤ a.toNat ∧ a.toNat ≤ 0x60) := by
  have check : ∀ h l : Fin 16, (fun a : UInt8 =>
      15 < (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 8 (BitVec.ofNat 64 a.toNat)) + 4294967215#32))).toNat ↔
          ¬(0x51 ≤ a.toNat ∧ a.toNat ≤ 0x60)) (UInt8.ofNat (16 * h.val + l.val)) := by
    decide +kernel
  have bound := a.toNat_lt
  have := check ⟨a.toNat / 16, by omega⟩ ⟨a.toNat % 16, by omega⟩
  rwa [Nat.div_add_mod, UInt8.ofNat_toNat] at this

set_option maxRecDepth 65536 in
/-- The signature script is a slice in the first three registers, the script of the output in the
next three, and the witness in the last three. -/
theorem leads_witnessCount (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m) (code : Linked G.p BtcdScriptAMD64.image m)
    (on : flags.witness = true)
    (ready : Ready G S r m [(r 4 + 8#64, 72)] [] (G.deep + 464) (6 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (len : r 3 = BitVec.ofNat 64 script.length) (at1 : r 1 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 0) script) (small : script.length < 2 ^ 31)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (len' : r 6 = BitVec.ofNat 64 key.length) (text' : Text G.base S (r 7) key)
    (small' : key.length < 2 ^ 31)
    (count : r 10 = BitVec.ofNat 64 witness.val.length) (few : witness.val.length < 2 ^ 63)
    (items : Rows G.base S 24 (fun a item => ItemAt G.base S a item.val) (r 9) witness.val)
    (short : ∀ item ∈ witness.val, item.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64ScriptWitnessCountBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptWitnessCountBase, r, f, m, fs⟩ [(r 4 + 8#64, 72)] (6 * G.fee)
        fun q _ => q 0 = BitVec.ofNat 64
          (countWitnessSigOps flags script key (witness.val.map (·.val)))) := by
  have ready' := ready
  xgo_start 56
  replace now := now.stores (m' := m) (by region)
  xgo_run 33
  refine leads_name (fun mid => Linked G.p BtcdSigOpsAMD64.image mid ∧
    Linked G.p BtcdScriptAMD64.image mid ∧
    Changes [(r 4 + 18446744073709551552#64, 64), (r 4 + 8#64, 72)] m mid ∧
    readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
    readLE mid (r 4 + 18446744073709551608#64) 8 = r 5)
    ⟨tokens, code, by region, by simp only [readMemory], by simp only [readMemory]⟩
    fun heap ⟨tokens', code', stores, back', saved'⟩ => ?_
  clear tokens code
  replace now := now.stores stores
  have nested (no : witnessProgram? key = none) (q : Nat → Word) (g : Flags)
      (mid : Midway G 56 r m q heap) (at0 : q 0 = r 0) (at3 : q 3 = r 3) (at1 : q 1 = r 1)
      (at7 : q 7 = r 7) (at6 : q 6 = BitVec.ofNat 64 key.length) (at9 : q 9 = r 9)
      (at10 : q 10 = r 10) (at11 : q 11 = r 11) :
      Leads G.p G.lib ⟨0x799b2b#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ScriptWitnessCountBase, r, f, m, fs⟩ [(r 4 + 8#64, 72)] (6 * G.fee)
          fun q _ => q 0 = BitVec.ofNat 64
            (countWitnessSigOps flags script key (witness.val.map (·.val)))) := by
    clear back' saved'
    have ready := ready'
    xgo_resume 56
    by_cases size : key.length = 23
    · obtain ⟨a, b, c, shown, own, first, second, last, test, ptr⟩ := RV64.Go.hash_bytes text' size
      replace shown : Shown (reads G.p) 1 _ := shown
      rw [size] at at6
      xgo_run
      have one' := same_byte a (k := 169) (by decide)
      have two' := same_byte b (k := 20) (by decide)
      have three' := same_byte c (k := 135) (by decide)
      rw [← one', ← two', ← three'] at test
      cases kind : isPayToScriptHash key with
      | false =>
        rw [witness_plain no kind]
        rw [kind] at test
        refine leads_branch (fun one => ?_) fun _ => ?_
        · xgo_run
          refine leads_branch (fun two => ?_) fun _ => ?_
          · xgo_run
            rw [ite_eq_right fun three => Bool.false_ne_true (test.mpr ⟨one, two, three⟩)]
            xgo_run
            xgo_return
          · xgo_run
            xgo_return
        · xgo_run
          xgo_return
      | true =>
        obtain ⟨one, two, three⟩ := test.mp kind
        rw [ite_eq_left one]
        xgo_run
        rw [ite_eq_left two]
        xgo_run
        rw [ite_eq_left three]
        xgo_run
        rw [ite_eq_right ptr]
        xgo_run
        xgo_call leads_pushOnly (cap := cap) rt lib table with q heap pushed
        xgo_run
        cases push : isPushOnly script with
        | false =>
          rw [push] at pushed
          rw [ite_eq_left (by rw [Go.low_byte, pushed]; rfl), witness_other no kind push]
          xgo_run
          xgo_return
        | true =>
          rw [push] at pushed
          rw [ite_eq_right (by rw [Go.low_byte, pushed]; decide)]
          xgo_run
          by_cases any : script = []
          · subst any
            rw [ite_eq_left (by rfl), witness_last on no kind (data := []) (by
              rw [pushOnlyLastData])]
            xgo_run
            xgo_return
            rfl
          rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr any))]
          xgo_run
          xgo_call leads_lastPush (cap := cap) rt lib table with q heap ⟨data, found, slice⟩
          obtain ⟨len'', ⟨c, at1', roomy'', big''⟩, -⟩ := id slice
          rw [witness_last on no kind found]
          have less := slice.short
          xgo_run
          by_cases none : data = []
          · subst none
            rw [ite_eq_left (by rfl)]
            xgo_run
            xgo_return
            rfl
          rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr none))]
          have text'' := slice.text text none
          xgo_run
          by_cases fits : 4 ≤ data.length ∧ data.length ≤ 42
          · rw [ite_eq_right ((size_test (by omega)).not.mpr (not_not_intro fits))]
            obtain ⟨a, b, shown, own, first, second, test⟩ :=
              RV64.Go.program_bytes text'' fits.1 fits.2
            replace shown : Shown (reads G.p) 1 _ := shown
            xgo_run
            cases is : witnessProgram? data with
            | none =>
              rw [is] at test
              replace test := test.not.mp Bool.false_ne_true
              rw [version_zero, keys_test, not_not] at test
              have low := a.toNat_lt
              have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 b.toNat)) =
                  BitVec.ofNat 64 b.toNat :=
                low_same b.toNat_lt (Nat.lt_trans b.toNat_lt (by decide))
              refine leads_branch (fun zero => ?_) fun zero => ?_
              · have zero' := (zero_byte a).mp zero
                xgo_run
                rw [wide, ite_eq_right fun same => test ⟨.inl zero', same.symm⟩]
                xgo_run
                xgo_return
              · xgo_run
                refine leads_branch (fun _ => ?_) fun ok => ?_
                · xgo_run
                  xgo_return
                · rw [version_test32, not_not] at ok
                  xgo_run
                  rw [wide, ite_eq_right fun same => test ⟨.inr ok, same.symm⟩]
                  xgo_run
                  xgo_return
            | some pair =>
              obtain ⟨version, program⟩ := pair
              rw [is] at test
              rw [version_zero, keys_test, not_not] at test
              obtain ⟨number, same⟩ := test.mp rfl
              have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 b.toNat)) =
                  BitVec.ofNat 64 b.toNat :=
                low_same b.toNat_lt (Nat.lt_trans b.toNat_lt (by decide))
              have finish (x : Nat → Word) (g : Flags) (mid : Midway G 56 r m x heap)
                  (at0 : x 0 = q 0) (at3 : x 3 = BitVec.ofNat 64 data.length) (at1 : x 1 = q 1) :
                  Leads G.p G.lib ⟨0x799bd8#64, x, g, heap, fs⟩
                    (Returned G ⟨btcdAMD64ScriptWitnessCountBase, r, f, m, fs⟩
                      [(r 4 + 8#64, 72)] (6 * G.fee) fun q _ => q 0 = BitVec.ofNat 64
                        (witnessSigOps version program (witness.val.map (·.val)))) := by
                have text3 : Text G.base S (x 0) data := at0 ▸ text''
                obtain ⟨top3, base3, thread3, low3, high3, forward3, back3, saved3⟩ := mid
                xgo_run
                rw [wide, ite_eq_left same.symm]
                xgo_run
                xgo_call leads_programCount (script := data) rt lib table with q' heap' counted
                xgo_run
                xgo_return
              refine leads_branch (fun zero => ?_) fun zero => ?_
              · exact finish _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
              · have zero' := (zero_byte a).not.mp zero
                xgo_run
                refine leads_branch (fun big => ?_) fun _ => ?_
                · rw [version_test32] at big
                  exact absurd (number.resolve_left zero') big
                · exact finish _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
          · rw [ite_eq_left ((size_test (by omega)).mpr fits), program_size fits]
            xgo_run
            xgo_return
    · rw [witness_plain no (RV64.Go.hash_size size)]
      xgo_run
      rw [ite_eq_right fun eq => size ((ofNat_same (by omega) (by omega)).mp eq)]
      xgo_run
      xgo_return
  xgo_run
  by_cases fits : 4 ≤ key.length ∧ key.length ≤ 42
  · rw [ite_eq_right ((size_test (by omega)).not.mpr (not_not_intro fits))]
    obtain ⟨a, b, shown, own, first, second, test⟩ := RV64.Go.program_bytes text' fits.1 fits.2
    replace shown : Shown (reads G.p) 1 _ := shown
    xgo_run
    cases is : witnessProgram? key with
    | none =>
      rw [is] at test
      replace test := test.not.mp Bool.false_ne_true
      rw [version_zero, keys_test, not_not] at test
      have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 b.toNat)) =
          BitVec.ofNat 64 b.toNat :=
        low_same b.toNat_lt (Nat.lt_trans b.toNat_lt (by decide))
      refine leads_branch (fun zero => ?_) fun zero => ?_
      · have zero' := (zero_byte a).mp zero
        xgo_run
        rw [wide, ite_eq_right fun same => test ⟨.inl zero', same.symm⟩]
        exact nested is _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
          (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      · xgo_run
        refine leads_branch (fun _ => ?_) fun ok => ?_
        · exact nested is _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
            (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
        · rw [version_test32, not_not] at ok
          xgo_run
          rw [wide, ite_eq_right fun same => test ⟨.inr ok, same.symm⟩]
          exact nested is _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
            (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    | some pair =>
      obtain ⟨version, program⟩ := pair
      rw [is] at test
      rw [version_zero, keys_test, not_not] at test
      obtain ⟨number, same⟩ := test.mp rfl
      rw [witness_own on is]
      have wide : BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 b.toNat)) =
          BitVec.ofNat 64 b.toNat :=
        low_same b.toNat_lt (Nat.lt_trans b.toNat_lt (by decide))
      have finish (x : Nat → Word) (g : Flags) (mid : Midway G 56 r m x heap)
          (at7 : x 7 = r 7) (at6 : x 6 = BitVec.ofNat 64 key.length) (at8 : x 8 = r 8)
          (at9 : x 9 = r 9) (at10 : x 10 = r 10) (at11 : x 11 = r 11) :
          Leads G.p G.lib ⟨0x799afc#64, x, g, heap, fs⟩
            (Returned G ⟨btcdAMD64ScriptWitnessCountBase, r, f, m, fs⟩ [(r 4 + 8#64, 72)]
              (6 * G.fee) fun q _ => q 0 = BitVec.ofNat 64
                (witnessSigOps version program (witness.val.map (·.val)))) := by
        obtain ⟨top3, base3, thread3, low3, high3, forward3, back3, saved3⟩ := mid
        xgo_run
        rw [wide, ite_eq_left same.symm]
        xgo_run
        xgo_call leads_programCount (script := key) rt lib table with q' heap' counted
        xgo_run
        xgo_return
      refine leads_branch (fun zero => ?_) fun zero => ?_
      · exact finish _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
          (by xtx_fact) (by xtx_fact)
      · have zero' := (zero_byte a).not.mp zero
        xgo_run
        refine leads_branch (fun big => ?_) fun _ => ?_
        · rw [version_test32] at big
          exact absurd (number.resolve_left zero') big
        · exact finish _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
            (by xtx_fact) (by xtx_fact) (by xtx_fact)
  · rw [ite_eq_left ((size_test (by omega)).mpr fits)]
    exact nested (program_size fits) _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain

import BtcLean.Impl.ISA.RV64.Chain.BtcdCountScript
import BtcLean.Impl.ISA.RV64.Chain.BtcdLastPush
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.HashBytes
import BtcLean.Impl.ISA.RV64.Chain.ProgramBytes

/-!
  # btcd's count for a payment to a script hash on RV64

  Checked claims:
  * `leads_precise`: the function `GetPreciseSigOpCount` returns the count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cap space : Nat}
  {script key : List UInt8}

/-- The empty script has no signature operations. -/
theorem count_nil {accurate : Bool} : sigOpCount accurate [] = 0 := by
  rw [sigOpCount, sigOpCountFrom]

set_option maxRecDepth 65536 in
/-- The signature script is a slice in the first three registers, and the script of the output in
the next three. -/
theorem leads_precise (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 48)] [] (G.deep + 392) (6 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 48))
    (len : r 11 = BitVec.ofNat 64 script.length) (at12 : r 12 = BitVec.ofNat 64 cap)
    (text : Text G S (r 10) script) (small : script.length < 2 ^ 31)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (len' : r 14 = BitVec.ofNat 64 key.length) (at15 : r 15 = BitVec.ofNat 64 space)
    (text' : Text G S (r 13) key) (small' : key.length < 2 ^ 31)
    (roomy' : key.length ≤ space) (big' : space < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64ScriptPreciseBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptPreciseBase, r, m⟩ [(r 2 + 8#64, 48)] (6 * G.fee) fun q _ =>
        q 10 = BitVec.ofNat 64 (payToScriptHashSigOpCount key script)) := by
  go_start 40
  have skirts := now.skirts
  go_run 62
  refine leads_name (fun mid => Linked G.p BtcdJumpsRV64.image mid ∧
    Linked G.p BtcdSigOpsRV64.image mid ∧ Linked G.p BtcdScriptRV64.image mid ∧
    readLE mid (r 2 + 18446744073709551576#64) 8 = r 1 ∧
    Changes [(r 2 + 18446744073709551576#64, 40), (r 2 + 8#64, 48)] m mid)
    ⟨jumps, tokens, code, by simp only [readMemory], by region⟩ fun mid state => ?_
  clear jumps tokens code
  obtain ⟨jumps, tokens, code, back, stores⟩ := state
  replace now := now.stores stores
  have still := now.world.still
  have plain (no : isPayToScriptHash key = false) (q : Nat → Word)
      (top : q 2 = r 2 + 18446744073709551576#64) (thread' : q 27 = G.thread) (at13 : q 13 = r 13)
      (at14 : q 14 = BitVec.ofNat 64 key.length) (at15' : q 15 = BitVec.ofNat 64 space) :
      Leads G.p G.lib ⟨0x2d6c90#64, q, mid⟩ (Returned G ⟨btcdRV64ScriptPreciseBase, r, m⟩
        [(r 2 + 8#64, 48)] (6 * G.fee) fun q _ =>
          q 10 = BitVec.ofNat 64 (payToScriptHashSigOpCount key script)) := by
    rw [payToScriptHashSigOpCount_of_not_isPayToScriptHash no]
    go_run
    go_call leads_countScript (accurate := true) (cap := space) rt lib table with q' heap counted
    go_run
    go_return
  by_cases size : key.length = 23
  · obtain ⟨a, b, c, shown, own, first, second, last, test, ptr⟩ := hash_bytes text' size
    rw [size] at len'
    go_run
    cases kind : isPayToScriptHash key with
    | false =>
      rw [kind] at test
      refine leads_branch (fun one => ?_) fun _ => ?_
      · go_run
        refine leads_branch (fun two => ?_) fun _ => ?_
        · go_run
          rw [ite_eq_right fun three => Bool.false_ne_true (test.mpr ⟨one, two, three⟩)]
          exact plain kind _ (by tx_fact) (by tx_fact) (by tx_fact) (by rw [size]; tx_fact)
            (by tx_fact)
        · exact plain kind _ (by tx_fact) (by tx_fact) (by tx_fact) (by rw [size]; tx_fact)
            (by tx_fact)
      · exact plain kind _ (by tx_fact) (by tx_fact) (by tx_fact) (by rw [size]; tx_fact)
            (by tx_fact)
    | true =>
      obtain ⟨one, two, three⟩ := test.mp kind
      rw [ite_eq_left one]
      go_run
      rw [ite_eq_left two]
      go_run
      rw [ite_eq_left three]
      go_run
      rw [ite_eq_right ptr]
      go_run
      by_cases any : script = []
      · subst any
        rw [ite_eq_left (by rfl)]
        go_run
        go_return
        rw [payToScriptHashSigOpCount_of_lastData kind (redeemScript := []) (by
          rw [pushOnlyLastData]), count_nil]
      have pos : 0 < script.length := List.length_pos_iff.mpr any
      rw [ite_eq_right (count_ne_zero (by omega) pos)]
      go_run
      go_call leads_pushOnly (cap := cap) rt lib table with q heap pushed
      go_run
      cases push : isPushOnly script with
      | false =>
        rw [ite_eq_left (by rfl), payToScriptHashSigOpCount_of_not_isPushOnly kind push]
        go_run
        go_return
      | true =>
        rw [ite_eq_right (by decide)]
        go_run
        go_call leads_lastPush (cap := cap) rt lib table with q heap ⟨data, found, slice⟩
        obtain ⟨len'', ⟨c, at12', roomy'', big''⟩, -⟩ := id slice
        rw [payToScriptHashSigOpCount_of_lastData kind found]
        have short := slice.short
        go_run
        by_cases none : data = []
        · subst none
          rw [ite_eq_left (by rfl)]
          go_run
          go_return
          rw [count_nil]
        rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr none))]
        have text'' := slice.text text none
        go_run
        go_call leads_countScript (accurate := true) (cap := c) rt lib table with q' heap counted
        go_run
        go_return
  · go_run
    rw [ite_eq_right (length_off (k := 23) (by decide) (by omega) (by omega) size)]
    exact plain (hash_size size) _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain

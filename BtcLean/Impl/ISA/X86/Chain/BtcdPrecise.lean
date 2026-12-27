import BtcLean.Impl.ISA.RV64.Chain.BtcdPrecise
import BtcLean.Impl.ISA.X86.Chain.BtcdCountScript
import BtcLean.Impl.ISA.X86.Chain.BtcdLastPush
import BtcLean.Impl.ISA.X86.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.ScriptBytes

/-!
  # btcd's count for a payment to a script hash on x86-64

  Checked claims:
  * `leads_precise`: the function `GetPreciseSigOpCount` returns the count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (count_nil)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cap space : Nat}
  {script key : List UInt8} {f : Flags} {fs : Word}

/-- A comparison of a byte with a literal. -/
theorem same_byte (a : UInt8) {k : Nat} (small : k < 256) :
    (BitVec.ofNat 64 a.toNat).setWidth 8 = BitVec.ofNat 8 k ↔
      BitVec.ofNat 64 k = BitVec.ofNat 64 a.toNat := by
  have low := a.toNat_lt
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The signature script is a slice in the first three registers, and the script of the output in
the next three. -/
theorem leads_precise (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m) (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 48)] [] (G.deep + 424) (6 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 48))
    (len : r 3 = BitVec.ofNat 64 script.length) (at1 : r 1 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 0) script) (small : script.length < 2 ^ 31)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (len' : r 6 = BitVec.ofNat 64 key.length) (at8 : r 8 = BitVec.ofNat 64 space)
    (text' : Text G.base S (r 7) key) (small' : key.length < 2 ^ 31)
    (roomy' : key.length ≤ space) (big' : space < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64ScriptPreciseBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptPreciseBase, r, f, m, fs⟩ [(r 4 + 8#64, 48)] (6 * G.fee)
        fun q _ => q 0 = BitVec.ofNat 64 (payToScriptHashSigOpCount key script)) := by
  have ready' := ready
  xgo_start 40
  xgo_run 32
  refine leads_name (fun mid => Linked G.p BtcdSigOpsAMD64.image mid ∧
    Linked G.p BtcdScriptAMD64.image mid ∧
    Changes [(r 4 + 18446744073709551568#64, 48), (r 4 + 8#64, 48)] m mid ∧
    readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
    readLE mid (r 4 + 18446744073709551608#64) 8 = r 5)
    ⟨tokens, code, by region, by simp only [readMemory], by simp only [readMemory]⟩
    fun heap ⟨tokens', code', stores, back', saved'⟩ => ?_
  clear tokens code
  replace now := now.stores stores
  have plain (no : isPayToScriptHash key = false) (q : Nat → Word) (g : Flags)
      (mid : Midway G 40 r m q heap) (at7 : q 7 = r 7) (at6 : q 6 = BitVec.ofNat 64 key.length)
      (at8' : q 8 = BitVec.ofNat 64 space) :
      Leads G.p G.lib ⟨0x7969bd#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ScriptPreciseBase, r, f, m, fs⟩ [(r 4 + 8#64, 48)] (6 * G.fee)
          fun q _ => q 0 = BitVec.ofNat 64 (payToScriptHashSigOpCount key script)) := by
    rw [payToScriptHashSigOpCount_of_not_isPayToScriptHash no]
    clear back' saved'
    have ready := ready'
    xgo_resume 40
    xgo_run
    xgo_call leads_countScript (accurate := true) (cap := space) rt lib table with q' heap counted
    xgo_run
    xgo_return
  xgo_run
  by_cases size : key.length = 23
  · obtain ⟨a, b, c, shown, own, first, second, last, test, ptr⟩ := RV64.Go.hash_bytes text' size
    replace shown : Shown (reads G.p) 1 _ := shown
    rw [size, ite_eq_left (by rfl)]
    xgo_run
    have one' := same_byte a (k := 169) (by decide)
    have two' := same_byte b (k := 20) (by decide)
    have three' := same_byte c (k := 135) (by decide)
    rw [← one', ← two', ← three'] at test
    cases kind : isPayToScriptHash key with
    | false =>
      rw [kind] at test
      refine leads_branch (fun one => ?_) fun _ => ?_
      · xgo_run
        refine leads_branch (fun two => ?_) fun _ => ?_
        · xgo_run
          rw [ite_eq_right fun three => Bool.false_ne_true (test.mpr ⟨one, two, three⟩)]
          exact plain kind _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
        · exact plain kind _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      · exact plain kind _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact)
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
      by_cases any : script = []
      · subst any
        rw [ite_eq_left (by rfl)]
        xgo_run
        xgo_return
        rw [payToScriptHashSigOpCount_of_lastData kind (redeemScript := []) (by
          rw [pushOnlyLastData]), count_nil]
      have pos : 0 < script.length := List.length_pos_iff.mpr any
      rw [ite_eq_right (count_ne_zero (by omega) pos)]
      xgo_run
      xgo_call leads_pushOnly (cap := cap) rt lib table with q heap pushed
      xgo_run
      cases push : isPushOnly script with
      | false =>
        rw [push] at pushed
        rw [ite_eq_left (by rw [pushed]; rfl),
          payToScriptHashSigOpCount_of_not_isPushOnly kind push]
        xgo_run
        xgo_return
      | true =>
        rw [push] at pushed
        rw [ite_eq_right (by rw [pushed]; decide)]
        xgo_run
        xgo_call leads_lastPush (cap := cap) rt lib table with q heap ⟨data, found, slice⟩
        obtain ⟨len'', ⟨c, at12', roomy'', big''⟩, -⟩ := id slice
        rw [payToScriptHashSigOpCount_of_lastData kind found]
        have short := slice.short
        xgo_run
        by_cases none : data = []
        · subst none
          rw [ite_eq_left (by rfl)]
          xgo_run
          xgo_return
          rw [count_nil]
        rw [ite_eq_right (count_ne_zero (by omega) (List.length_pos_iff.mpr none))]
        have text'' := slice.text text none
        xgo_run
        xgo_call leads_countScript (accurate := true) (cap := c) rt lib table with q' heap counted
        xgo_run
        xgo_return
  · rw [ite_eq_right fun eq => size ((ofNat_same (by omega) (by omega)).mp eq)]
    exact plain (RV64.Go.hash_size size) _ _ (by xgo_midway) (by xtx_fact) (by xtx_fact)
      (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain

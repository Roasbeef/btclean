import BtcLean.Impl.ISA.X86.Chain.BtcdAddInt
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.X86.Chain.BtcdNewBuilder
import BtcLean.Impl.ISA.X86.Chain.BtcdWitnessCompare
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict
import BtcLean.Impl.ISA.X86.Chain.HeightLibs

/-!
  # btcd's compareScript on x86-64

  The function pushes a height to a new script and tests that the script of the coinbase
  starts with it.

  Checked claims:
  * `leads_compareScript`: the result is nil exactly if the script starts with the push.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Text count_lt)
open BtcLean.Impl.ISA.RV64.Chain (bytes_equal)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}
  {script : List UInt8} {n : Nat}

/-- `memequal` compares an input with new bytes. -/
theorem leads_equalOld (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 3, n)] G.deep 0) (size : r 1 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 32) (one : Text G.base S (r 0) x) (shown : Shown (reads G.p) 1 (r 3, n))
    (two : Symbolic.Bytes m (r 3) y) (len : x.length = n) (len' : y.length = n) :
    Leads G.p G.lib ⟨0x4037a0#64, r, f, m, fs⟩
      (Returned G ⟨0x4037a0#64, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 = if x = y then 1#8 else 0#8) := by
  have own : Within S.I (r 0, n) := len ▸ one.own
  simp only [← bytes_equal (one.bytes ready.world.still) two len len']
  refine lib.memequal S r f m fs n { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨(ready.inputs (l' := [(r 0, n)]) ?_).shown _ (.head _),
      ready.shown⟩ } size small (len ▸ one.shown) shown
  exact fun s mem => List.mem_singleton.mp mem ▸ own

set_option maxRecDepth 65536 in
/-- The script does not start with the push. -/
private theorem leads_scriptDiffers {q : Nat → Word} {g : Flags} {heap : Memory} {cost : Nat}
    (rt : Runtime G) (gl : Globals G S)
    (code : Linked G.p BtcdBlockContextAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 352 + 128) cost)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 24)], cost, m⟩ (r 4 + 18446744073709551488#64)
      (G.deep + 352) [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 24)]
      [(r 4 + 18446744073709551488#64, 128), (r 4 + 8#64, 24), (r 4, 8)] [] (3 * G.fee) heap)
    (mid : Midway G 120 r m q heap) (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) :
    Leads G.p G.lib ⟨0x7c36a4#64, q, g, heap, fs⟩ (Returned G
      ⟨btcdAMD64CompareScriptBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] cost
        fun q _ => q 0 = ruleErrorTable) := by
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 120
  xgo_run
  xgo_call rt.convT32 with v heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v 0, 4)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- compareScript gets a height and the script. -/
theorem leads_compareScript (libs : HeightLibs G S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 352 + 128) (7 * G.fee + 34))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24)) {v : Int} (bound : -2 ^ 31 ≤ v)
    (bound' : v < 2 ^ 31) (height : (r 0).setWidth 32 = BitVec.ofInt 32 v)
    (text : Text G.base S (r 3) script) (size : r 1 = BitVec.ofNat 64 script.length)
    (small : script.length < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64CompareScriptBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CompareScriptBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (7 * G.fee + 34)
        fun q _ => Verdict (pushInt64 v <+: script) (q 0)) := by
  obtain ⟨rt, lib, msg, gl, types, builder⟩ := libs
  have entry := ready
  xgo_start 120
  xgo_run
  xgo_call leads_newBuilder (c := r 4 + 18446744073709551544#64) rt types builder code
    with q heap ⟨d, fresh, fresh', apart, cells, array, at_⟩
  have sign : (BitVec.ofInt 32 v).signExtend 64 = BitVec.ofInt 64 v := by
    rw [BitVec.signExtend, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [height, sign] at spares
  xgo_run
  obtain ⟨data, len, cap, fine⟩ := at_
  xgo_call leads_addInt (d := d) (v := v) rt msg types code bound bound'
    with u heap ⟨same, d', new, mine, data, len, fine, value⟩
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory]⟩
  have few : (pushInt64 v).length ≤ 6 :=
    pushInt64_length_le_of_lt (k := 5) (by decide) (by rw [abs_lt]; omega)
  generalize eq : pushInt64 v = push at *
  have word : (BitVec.ofNat 64 push.length).toInt = push.length := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  have word' : (BitVec.ofNat 64 script.length).toInt = script.length := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  xgo_run
  rw [word, word']
  by_cases less : (script.length : Int) < push.length
  · rw [ite_eq_left less]
    exact (leads_scriptDiffers rt gl code entry (by go_state) (by xgo_midway) args).mono
      fun s back => back.imp fun q heap bad => .no (fun h => by have := h.length_le; omega) bad
  rw [ite_eq_right less]
  xgo_run
  have front : Text G.base S (r 3) (script.take push.length) :=
    Text.left (ys := script.drop push.length) (by rwa [List.take_append_drop])
  have shown : Shown (reads G.p) 1 (d', push.length) := mine.toShown
  rename' now => entered
  have now := entered
  xgo_call leads_equalOld lib (x := script.take push.length) (y := push) (n := push.length)
    with w heap test
  · exact Symbolic.Bytes.same value rfl (by region)
  · rw [List.length_take]
    omega
  xgo_run
  by_cases same : script.take push.length = push
  · rw [ite_eq_left same] at test
    rw [ite_eq_right (by rw [test]; decide)]
    xgo_run
    xgo_return
    exact .yes (List.prefix_iff_eq_take.mpr same.symm) (by xtx_fact)
  · rw [ite_eq_right same] at test
    rw [ite_eq_left (by rw [test])]
    exact (leads_scriptDiffers rt gl code entry (by go_state) (by xgo_midway) args).mono
      fun s back => back.imp fun q heap bad =>
        .no (fun h => same (List.prefix_iff_eq_take.mp h).symm) bad

end BtcLean.Impl.ISA.X86.Chain

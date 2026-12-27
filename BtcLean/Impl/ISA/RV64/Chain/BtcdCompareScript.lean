import BtcLean.Impl.ISA.RV64.Chain.BtcdAddInt
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.RV64.Chain.BtcdNewBuilder
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict
import BtcLean.Impl.ISA.RV64.Chain.HeightLibs

/-!
  # btcd's compareScript on RV64

  The function pushes a height to a new script and tests that the script of the coinbase
  starts with it.

  Checked claims:
  * `leads_compareScript`: the result is nil exactly if the script starts with the push.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {script : List UInt8} {n : Nat}

/-- `memequal` compares an input with new bytes. -/
theorem leads_equalOld (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 11, n)] G.deep 0) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 32) (one : Text G S (r 10) x) (shown : Shown G.p.readable 1 (r 11, n))
    (two : Symbolic.Bytes m (r 11) y) (len : x.length = n) (len' : y.length = n) :
    Leads G.p G.lib ⟨0x12570#64, r, m⟩
      (Returned G ⟨0x12570#64, r, m⟩ [] 0 fun q _ => q 10 = if x = y then 1#64 else 0#64) := by
  have own : Within S.I (r 10, n) := len ▸ one.own
  simp only [← bytes_equal (one.bytes ready.world.still) two len len']
  refine lib.memequal S r m n { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨(ready.inputs (l' := [(r 10, n)]) ?_).shown _ (.head _),
      ready.shown⟩ } size small (len ▸ one.shown) shown
  exact fun s mem => List.mem_singleton.mp mem ▸ own

set_option maxRecDepth 65536 in
/-- The script does not start with the push. -/
private theorem leads_scriptDiffers {q : Nat → Word} {heap : Memory} {cost : Nat} (rt : Runtime G)
    (ruleError : Constant S btcdRV64RuleErrorTypeBase btcdRV64RuleErrorType)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdBlockContextRV64.image heap)
    (now : Now G S ⟨r 2, [(r 2 + 8#64, 32)], cost, m⟩ (r 2 + 18446744073709551496#64)
      (G.deep + 344) [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 32)]
      [(r 2 + 18446744073709551496#64, 120), (r 2 + 8#64, 32)] [] (3 * G.fee) heap)
    (frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551496#64, 120))
    (away : Away (r 2 + 18446744073709551496#64, 120) [(r 2 + 8#64, 32)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (link : (r 1).toNat % 2 = 0)
    (thread' : r 27 = G.thread) (top : q 2 = r 2 + 18446744073709551496#64)
    (thread : q 27 = G.thread) (back : readLE heap (r 2 + 18446744073709551496#64) 8 = r 1) :
    Leads G.p G.lib ⟨0x2f5316#64, q, heap⟩ (Returned G ⟨btcdRV64CompareScriptBase, r, m⟩
      [(r 2 + 8#64, 32)] cost fun q _ => q 10 = ruleErrorTable) := by
  have type : Within S.I (0x51b560#64, 48) := ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.convT32 _ _ _ with u heap ⟨some, held, unseen, box, value⟩
  go_run
  go_call rt.sprintf _ _ _ [(u 10, 4)] 1 with v heap ⟨short, text, own⟩
  · go_prints
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .number _ 4 (by decide) (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with v heap ⟨new, _, _⟩
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- compareScript gets a height and the script. -/
theorem leads_compareScript (libs : HeightLibs G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdBlockContextRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 344 + 120) (7 * G.fee + 34))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) {v : Int} (bound : -2 ^ 31 ≤ v)
    (bound' : v < 2 ^ 31) (height : (r 10).setWidth 32 = BitVec.ofInt 32 v)
    (text : Text G S (r 11) script) (size : r 12 = BitVec.ofNat 64 script.length)
    (small : script.length < 2 ^ 62) :
    Leads G.p G.lib ⟨btcdRV64CompareScriptBase, r, m⟩ (Returned G ⟨btcdRV64CompareScriptBase, r, m⟩
      [(r 2 + 8#64, 32)] (7 * G.fee + 34) fun q _ => Verdict (pushInt64 v <+: script) (q 10)) := by
  obtain ⟨rt, lib, msg, gl, types, builder⟩ := libs
  go_start 120
  go_run
  go_call leads_newBuilder (c := r 2 + 18446744073709551552#64) rt types builder jumps code
    with q heap ⟨d, fresh, fresh', apart, cells, array, at_⟩
  · simp only [readMemory]
  · simp only [readMemory]
  · simp only [readMemory]
  have sign : (BitVec.ofInt 32 v).signExtend 64 = BitVec.ofInt 64 v := by
    rw [BitVec.signExtend, BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [height, sign] at spares
  go_run
  go_call leads_addInt (d := d) (v := v) rt msg types jumps code bound bound'
    with u heap ⟨same, d', new, mine, data, len, fine, value⟩
  have few : (pushInt64 v).length ≤ 6 :=
    pushInt64_length_le_of_lt (k := 5) (by decide) (by rw [abs_lt]; omega)
  generalize eq : pushInt64 v = push at *
  have ruleError := gl.ruleError
  go_run
  refine leads_branch (fun less => ?_) fun enough => ?_
  · rw [count_lt (by omega) (by omega)] at less
    exact (leads_scriptDiffers rt ruleError jumps code (by go_state) frame away args link thread
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [readMemory])).mono
        fun s back => back.imp fun q heap bad => .no (fun h => by have := h.length_le; omega) bad
  rw [count_lt (by omega) (by omega)] at enough
  go_run
  have front : Text G S (r 11) (script.take push.length) :=
    Text.left (ys := script.drop push.length) (by rwa [List.take_append_drop])
  rename' now => entry
  have now := entry
  go_call leads_equalOld lib (x := script.take push.length) (y := push) (n := push.length)
    with w heap test
  · rw [List.length_take]
    omega
  go_run
  by_cases same : script.take push.length = push
  · rw [ite_eq_left same, ite_eq_right (by decide)]
    go_run
    go_return
    exact .yes (List.prefix_iff_eq_take.mpr same.symm) rfl
  · rw [ite_eq_right same, ite_eq_left (by decide)]
    exact (leads_scriptDiffers rt ruleError jumps code (by go_state) frame away args link thread
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [readMemory])).mono
        fun s back => back.imp fun q heap bad =>
          .no (fun h => same (List.prefix_iff_eq_take.mp h).symm) bad

end BtcLean.Impl.ISA.RV64.Chain

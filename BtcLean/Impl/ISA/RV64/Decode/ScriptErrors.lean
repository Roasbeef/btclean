import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.RV64.Decode.DecodeLibrary
import BtcLean.Impl.ISA.RV64.Decode.DecodeTables
import BtcLean.Impl.ISA.RV64.Decode.GoRest

/-!
  # The errors of readScriptBuf in btcd on RV64

  The function refuses a script that is too long.

  Checked claims:

  * `scriptError_large`, `scriptError_full`: each copy of the code returns an
    error and leaves the script buffer alone.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

/-- The ranges that readScriptBuf may write. -/
abbrev scriptRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 2 + 8#64, 72), (r 11, 40), (r 13, 8), (r 16, 72), (s.array, 8 * s.room), s.free]

/-- The cost of readScriptBuf. -/
abbrev scriptCost (G : Program) (s : Arena) : Nat := climb G s.size + 8 * G.fee

/-- The function is about to return an error about the length. -/
structure ScriptState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (s : Arena)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state of the run. -/
  now : Now G S ⟨r 2, scriptRanges r s, scriptCost G s, m⟩ (r 2 + 18446744073709551440#64)
    (G.deep + 48 + 64 + 152)
    ((r 2 + 18446744073709551440#64, 176) :: scriptRanges r s)
    ((r 2 + 18446744073709551440#64, 176) :: scriptRanges r s) [] (climb G s.size + 5 * G.fee) heap
  /-- The code. -/
  code : Linked G.p BtcdDecodeRV64.image heap
  /-- The jumps of the linker. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The script buffer. -/
  arena : ArenaAt G heap (r 16) s
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551440#64) 8 = r 1
  /-- The slot with the script buffer. -/
  slot : readLE heap (r 2 + 56#64) 8 = r 16
  /-- The name of the field. -/
  name : readLE heap (r 2 + 64#64) 8 = r 17
  /-- Its length. -/
  length : readLE heap (r 2 + 72#64) 8 = r 8
  /-- The stack pointer. -/
  top : u 2 = r 2 + 18446744073709551440#64
  /-- The goroutine. -/
  thread : u 27 = G.thread

/-- The code at `at_` returns an error from readScriptBuf. -/
def ScriptError (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (s : Arena)
    (at_ : Word) : Prop :=
  ∀ (u : Nat → Word) (heap : Memory), ScriptState G S r m s u heap →
    Leads G.p G.lib ⟨at_, u, heap⟩
      (Returned G ⟨btcdRV64ReadScriptBase, r, m⟩ (scriptRanges r s) (scriptCost G s)
        fun q heap => q 13 ≠ 0#64 ∧ ArenaStep G m heap (r 16) s s 0#64 0 (8 * G.fee))

set_option maxRecDepth 65536 in
/-- The length is larger than 4,000,000. -/
theorem scriptError_large (rt : Runtime G) (lib : DecodeLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 48 + 64 + 152 + 176) (scriptCost G s))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (name : Within S.I (r 17, n)) (shown : Shown G.p.readable 1 (r 17, n))
    (length : r 8 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096) :
    ScriptError G S r m s (btcdRV64ReadScriptBase + 100#64) := by
  intro u heap state
  obtain ⟨now, code, jumps, arena, back, slot, name', length', top, thread'⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  go_rest 176
  have type : Within S.I (0x51aaa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x51aaa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0x5e2f98#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5e2f98#64, 344) := tables.limits.shown
  have barrier := rt.flag
  go_hold name
  go_hold limits
  go_run
  have full : BitVec.ofNat 64 n ≠ 0#64 := by bv_omega
  go_call lib.convTstring with v₁ heap₁ ⟨text, own₁, ptr₁, len₁⟩
  go_run
  go_call rt.convT64 with v₂ heap₂ ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_call rt.sprintf _ _ _ [(v₁ 10, 16), (r 17, n), (v₂ 10, 8), (0x5e2f98#64, 344)] 3
    with q heap ⟨short, text, own⟩
  · go_args
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · refine .text (r 17) n own₁.toShown ?_ ?_ few shown ?_
      · rv_fact
      · rv_fact
      · region
    · exact .number _ 8 (by decide) (by region) (by region)
    · exact .number _ 8 (by decide) (by region) (by region)
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  go_run
  go_meet 0x2afba4 [10 ↦ v 10] with w heap₃
  go_run
  go_return
  have after := now.stores (m' := storeLE 8 heap₃ (v 10 + 16#64) (w 5)) (by region)
  have room := after.room
  unfold scriptCost at room
  dsimp only at room
  exact ⟨by decide, .none (arena.same (by region) (by region)) (by omega)⟩

set_option maxRecDepth 65536 in
/-- The script buffer has no room for the script. -/
theorem scriptError_full (rt : Runtime G) (lib : DecodeLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 48 + 64 + 152 + 176) (scriptCost G s))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 72))
    (name : Within S.I (r 17, n)) (shown : Shown G.p.readable 1 (r 17, n))
    (length : r 8 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096) :
    ScriptError G S r m s (btcdRV64ReadScriptBase + 316#64) := by
  intro u heap state
  obtain ⟨now, code, jumps, arena, back, slot, name', length', top, thread'⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  go_rest 176
  have type : Within S.I (0x51aaa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x51aaa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have self := arena.self
  have barrier := rt.flag
  go_hold name
  go_run
  have full : BitVec.ofNat 64 n ≠ 0#64 := by bv_omega
  go_call lib.convTstring with v₁ heap₁ ⟨text, own₁, ptr₁, len₁⟩
  go_run
  go_call rt.convT64 with v₂ heap₂ ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  go_run
  go_call rt.convT64 with v₃ heap₃ ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  go_run
  go_call rt.sprintf _ _ _ [(v₁ 10, 16), (r 17, n), (v₂ 10, 8), (v₃ 10, 8)] 3
    with q heap ⟨short, text, own⟩
  · go_args
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · refine .text (r 17) n own₁.toShown ?_ ?_ few shown ?_
      · rv_fact
      · rv_fact
      · region
    · exact .number _ 8 (by decide) (by region) (by region)
    · exact .number _ 8 (by decide) (by region) (by region)
  go_run
  go_call rt.newObject _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  go_run
  go_meet 0x2afc8c [10 ↦ v 10] with w heap₄
  go_run
  go_return
  have after := now.stores (m' := storeLE 8 heap₄ (v 10 + 16#64) (w 5)) (by region)
  have room := after.room
  unfold scriptCost at room
  dsimp only at room
  exact ⟨by decide, .none (arena.same (by region) (by region)) (by omega)⟩

end BtcLean.Impl.ISA.RV64.Decode

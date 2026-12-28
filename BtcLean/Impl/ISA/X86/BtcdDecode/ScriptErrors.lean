import BtcLean.Impl.ISA.RV64.Decode.ArenaStep
import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeLibrary
import BtcLean.Impl.ISA.X86.BtcdDecode.DecodeTables
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.Runtime
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The errors of readScriptBuf in btcd on x86-64

  The function refuses a script that is too long.

  Checked claims:

  * `scriptError_large`, `scriptError_full`: each copy of the code returns an
    error and leaves the script buffer alone.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaAt ArenaStep climb)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- The ranges that readScriptBuf may write. -/
abbrev scriptRanges (r : Nat → Word) (s : Arena) : List (Word × Nat) :=
  [(r 4 + 8#64, 72), (r 3, 40), (r 7, 8), (r 9, 72), (s.array, 8 * s.room), s.free]

/-- The cost of readScriptBuf. -/
abbrev scriptCost (G : Program) (s : Arena) : Nat := climb G.base s.size + 8 * G.fee

/-- The function is about to return an error about the length `n` of the script. -/
structure ScriptState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (s : Arena)
    (n : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The state of the run. -/
  now : Now G.base S ⟨r 4, scriptRanges r s, scriptCost G s, m⟩ (r 4 + 18446744073709551432#64)
    (G.deep + 56 + 72 + 160)
    ((r 4 + 18446744073709551432#64, 184) :: scriptRanges r s)
    ((r 4 + 18446744073709551432#64, 184) :: (scriptRanges r s ++ [(r 4, 8)])) []
    (climb G.base s.size + 5 * G.fee) heap
  /-- The code. -/
  code : Linked G.p BtcdDecodeAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 176 r m u heap
  /-- The script buffer. -/
  arena : ArenaAt G.base heap (r 9) s
  /-- The slot with the script buffer. -/
  slot : readLE heap (r 4 + 56#64) 8 = r 9
  /-- The name of the field. -/
  name : readLE heap (r 4 + 64#64) 8 = r 10
  /-- Its length. -/
  length : readLE heap (r 4 + 72#64) 8 = r 11
  /-- The length of the script. -/
  count : readLE heap (r 4 + 18446744073709551528#64) 8 = BitVec.ofNat 64 n

/-- The code at `at_` returns an error from readScriptBuf about the length `n`. -/
def ScriptError (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (f : Flags) (fs : Word)
    (s : Arena) (n : Nat) (at_ : Word) : Prop :=
  ∀ (u : Nat → Word) (g : Flags) (heap : Memory), ScriptState G S r m s n u heap →
    Leads G.p G.lib ⟨at_, u, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ReadScriptBase, r, f, m, fs⟩ (scriptRanges r s) (scriptCost G s)
        fun q heap => q 7 ≠ 0#64 ∧ ArenaStep G.base m heap (r 9) s s 0#64 0 (8 * G.fee))

set_option maxRecDepth 65536 in
/-- The length is larger than 4,000,000. -/
theorem scriptError_large (rt : Runtime G) (lib : DecodeLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n k : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 56 + 72 + 160 + 184)
      (scriptCost G s))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (name : Within S.I (r 10, n)) (shown : Shown (reads G.p) 1 (r 10, n))
    (length : r 11 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096) :
    ScriptError G S r m f fs s k (btcdAMD64ReadScriptBase + 108#64) := by
  intro u g heap state
  obtain ⟨now, code, mid, arena, slot, name', length', count⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  simp only [List.cons_append, List.nil_append] at now
  have type : Within S.I (0xa31180#64, 48) := tables.messageError.own
  have size : readLE S.start 0xa31180#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0xaf8268#64, 192) := tables.limits.constant.own
  have limits' : Shown (reads G.p) 8 (0xaf8268#64, 192) := tables.limits.shown
  have flag := rt.flag
  xgo_resume 176
  go_hold name
  go_hold limits
  xgo_run
  have full : BitVec.ofNat 64 n ≠ 0#64 := by bv_omega
  xgo_call lib.convTstring with v₁ heap₁ ⟨text, own₁, ptr₁, len₁⟩
  xgo_run
  xgo_call rt.convT64 with v₂ heap₂ ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v₁ 0, 16), (r 10, n), (v₂ 0, 8), (0xaf8268#64, 192)] 3
    with q heap ⟨short, text, own⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · refine .text (r 10) n own₁.toShown ?_ ?_ few shown ?_
      · x_fact
      · x_fact
      · region
    · exact .number _ 8 (by decide) (by region) (by region)
    · exact .number _ 8 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  xgo_run
  xgo_meet 0x76d753 [0 ↦ v 0, 2 ↦ q 0] with w heap
  xgo_run
  xgo_return
  have after := now.stores (m' := storeLE 8 heap (v 0 + 16#64) (q 0)) (by region)
  have room := after.room
  unfold scriptCost at room
  dsimp only at room
  refine ⟨by decide, .none (arena.same (by region) (by region)) ?_⟩
  change G.heap.room m ≤ G.heap.room (storeLE 8 heap (v 0 + 16#64) (q 0)) + 8 * G.fee
  omega

set_option maxRecDepth 65536 in
/-- The script buffer has no room for the script. -/
theorem scriptError_full (rt : Runtime G) (lib : DecodeLibrary G) (tables : DecodeTables G S)
    {s : Arena} {n k : Nat}
    (ready : Ready G S r m (scriptRanges r s) [] (G.deep + 56 + 72 + 160 + 184)
      (scriptCost G s))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 72))
    (name : Within S.I (r 10, n)) (shown : Shown (reads G.p) 1 (r 10, n))
    (length : r 11 = BitVec.ofNat 64 n) (some : 0 < n) (few : n ≤ 4096) :
    ScriptError G S r m f fs s k (btcdAMD64ReadScriptBase + 398#64) := by
  intro u g heap state
  obtain ⟨now, code, mid, arena, slot, name', length', count⟩ := state
  unfold scriptRanges at ready now
  unfold Arena.free at ready now
  simp only [List.cons_append, List.nil_append] at now
  have type : Within S.I (0xa31180#64, 48) := tables.messageError.own
  have size : readLE S.start 0xa31180#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have self : Owned (reads G.p) (writes G.p) 8 (r 9, 72) := arena.self
  have flag := rt.flag
  xgo_resume 176
  go_hold name
  xgo_run
  have full : BitVec.ofNat 64 n ≠ 0#64 := by bv_omega
  xgo_call lib.convTstring with v₁ heap₁ ⟨text, own₁, ptr₁, len₁⟩
  xgo_run
  xgo_call rt.convT64 with v₂ heap₂ ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  xgo_run
  xgo_call rt.convT64 with v₃ heap₃ ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(v₁ 0, 16), (r 10, n), (v₂ 0, 8), (v₃ 0, 8)] 3
    with q heap ⟨short, text, own⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero]
    · refine .text (r 10) n own₁.toShown ?_ ?_ few shown ?_
      · x_fact
      · x_fact
      · region
    · exact .number _ 8 (by decide) (by region) (by region)
    · exact .number _ 8 (by decide) (by region) (by region)
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with v heap ⟨new, obj, _⟩
  xgo_run
  xgo_meet 0x76d893 [0 ↦ v 0, 2 ↦ q 0] with w heap
  xgo_run
  xgo_return
  have after := now.stores (m' := storeLE 8 heap (v 0 + 16#64) (q 0)) (by region)
  have room := after.room
  unfold scriptCost at room
  dsimp only at room
  refine ⟨by decide, .none (arena.same (by region) (by region)) ?_⟩
  change G.heap.room m ≤ G.heap.room (storeLE 8 heap (v 0 + 16#64) (q 0)) + 8 * G.fee
  omega

end BtcLean.Impl.ISA.X86.BtcdDecode

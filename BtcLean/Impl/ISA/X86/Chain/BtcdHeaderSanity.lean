import BtcLean.Impl.ISA.RV64.Chain.BtcdCheckPow
import BtcLean.Impl.ISA.RV64.Chain.SanityVerdict
import BtcLean.Impl.ISA.X86.Chain.BtcdCheckPow
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.BtcdTime

/-!
  # The checks of btcd that need no other block

  CheckBlockHeaderSanity checks the proof of work. Then it checks that the time
  has no part of a second and that it is at most two hours ahead of the clock.
  The clock is an interface value, so the code reads the address of its method
  from a table.

  Checked claims:
  * `leads_headerSanity`: the function returns a verdict that
    `SanityVerdict` allows. By `sanityVerdict_iff` it returns no error exactly
    for the headers that meet the two rules of the consensus model.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BigAt Given Now epoch errorSize)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {h : BlockHeader}
  {d p : Word} {len cap : Nat} {limit : Int} {times : Nat → Prop} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The error for a time in the future. -/
private theorem leads_futureError (rt : Runtime G)
    (code : Linked G.p BtcdHeaderAMD64.image heap)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 40)] [] (G.deep + 352 + 104) (12 * G.fee))
    (mid : Midway G 96 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 40)], 12 * G.fee, m⟩ (r 4 + 18446744073709551512#64)
      (G.deep + 352) [(r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 40)]
      [(r 0, 104), (r 4 + 18446744073709551512#64, 104), (r 4 + 8#64, 40), (r 4, 8)] []
        (3 * G.fee) heap)
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (head : HeaderAt G S (r 0) h)
    (slot : readLE heap (r 4 + 8#64) 8 = r 0) {V : Option Nat → Prop} (verdict : V (some 6)) :
    Leads G.p G.lib ⟨0x7c2908#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64HeaderSanityBase, r, f, m, fs⟩ [(r 4 + 8#64, 40)] (12 * G.fee)
        fun q heap =>
        ∃ e, V e ∧ RuleVerdict G m heap q e) := by
  have flag := rt.flag
  have own : Within S.I (0xa42ba0#64, 48) := types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  have own' : Within S.I (0xaa25c0#64, 48) := types.time.own
  have size' : readLE S.start 0xaa25c0#64 8 = 24#64 := types.time.read 0 8 24 (by decide)
  have shown := head.shown
  have mine := head.own
  have zone := head.zone
  xgo_resume 96
  have zone' : readLE heap (r 0 + 88#64) 8 = 0#64 ∨ readLE heap (r 0 + 88#64) 8 = localZone := by
    simpa only [readMemory] using zone
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh, object, copy⟩
  replace zone' : readLE heap (q 0 + 16#64) 8 = 0#64 ∨
      readLE heap (q 0 + 16#64) 8 = localZone := by
    simpa only [readMemory, BitVec.add_assoc, addLiterals] using zone'
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(q 0, 24)] 1 with u heap ⟨text, fresh', string⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    refine .time (by region) ?_ (by region)
    simpa only [readMemory] using zone'
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with q heap ⟨fresh₂, error, copy'⟩
  xgo_run
  xgo_return
  refine ⟨_, verdict, .fail rfl (made _ (.head _)) error ?_⟩
  simp only [↓readPut, readMemory]

set_option maxRecDepth 65536 in
/-- CheckBlockHeaderSanity gets a header, the limit, a clock and the flags. -/
theorem leads_headerSanity (rt : Runtime G) (big : BigLibrary G) (hashes : HashLibrary G)
    (clock : Clock G p times)
    (work : Linked G.p BtcdWorkAMD64.image m)
    (code : Linked G.p BtcdHeaderAMD64.image m) (time : Linked G.p BtcdTimeAMD64.image m)
    (types : BtcdTypes S) (tables : BtcdTables G S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 40)] [] (G.deep + 352 + 104) (12 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (head : HeaderAt G S (r 0) h) (max : BigAt G.base S (r 3) d len cap limit)
    (source : r 1 = 0xb00940#64) (at_ : r 7 = p) :
    Leads G.p G.lib ⟨btcdAMD64HeaderSanityBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64HeaderSanityBase, r, f, m, fs⟩ [(r 4 + 8#64, 40)] (12 * G.fee)
        fun q heap =>
        ∃ e, SanityVerdict limit h (r 6 &&& 2#64 == 0#64) times e ∧ RuleVerdict G m heap q e) := by
  have flag := rt.flag
  have shown := head.shown
  have own := head.own
  have nanos := head.nanos
  have seconds := head.time
  have shown' : Shown (reads G.p) 8 (0xb00940#64, 48) := tables.medianTime.shown
  have own' : Within S.I (0xb00940#64, 48) := tables.medianTime.constant.own
  have method : readLE S.start 0xb00960#64 8 = 0x7b4440#64 :=
    tables.medianTime.constant.read 32 8 0x7b4440 (by decide)
  have shown₂ := globals.zone_shown
  have own₂ := globals.zone_own
  have zone := globals.zone
  xgo_start 96
  xgo_run
  xgo_call leads_checkPow rt big hashes work code types with q heap
    ⟨type, fresh, error, broken, nil⟩
  rw [flag_and (c := 2) _ (by decide)] at type fresh error broken nil now skirts
  generalize (r 6 &&& 2#64 == 0#64) = check at *
  cases eq : powVerdict limit h check with
  | some c =>
    rw [eq] at type fresh error broken now skirts
    simp only [errorSize, reduceCtorEq, ite_false] at type fresh error now skirts
    xgo_run
    xgo_return
    exact ⟨_, .pow c eq, .fail type (made _ (.head _)) error (broken c rfl)⟩
  | none =>
    rw [eq] at type fresh error nil now skirts
    simp only [ite_true] at type
    replace nil := nil rfl
    clear fresh error broken
    replace now := now.input own
    xgo_run
    xgo_call leads_timeEqual time with q heap same
    simp only [ite_true] at same
    xgo_run
    rw [ite_eq_right (by rw [same]; decide)]
    xgo_run
    xgo_call clock.adjustedTime _ _ _ _ _ with q heap ⟨clockTime, some, low, wall, ext, loc⟩
    xgo_run
    xgo_call leads_timeAdd (v := 7200#64) time with q heap ⟨wall', ext', loc'⟩
    · rw [stamp_toInt (by omega)]
      omega
    · rw [stamp_toInt (by omega)]
      have : epoch < 2 ^ 61 := by decide
      omega
    have sum : (BitVec.ofNat 64 (clockTime + epoch) + 7200#64).toInt =
        clockTime + epoch + 7200 := by
      have : epoch < 2 ^ 61 := by decide
      rw [toInt_later (s := 7200) (by decide) (by rw [stamp_toInt (by omega)]; omega)
        (by rw [stamp_toInt (by omega)]; omega), stamp_toInt (by omega)]
    have mine : (BitVec.ofNat 64 (h.time.toNat + epoch)).toInt = h.time.toNat + epoch :=
      stamp_toInt (by have := h.time.toNat_lt; omega)
    xgo_run
    xgo_call leads_timeAfter time with q heap late
    rw [sum, mine] at late
    by_cases far : clockTime + 7200 < h.time.toNat
    · rw [ite_eq_left (by omega)] at late
      have verdict := SanityVerdict.time (times := times) clockTime eq some
      rw [ite_eq_left far] at verdict
      xgo_run
      rw [ite_eq_right (by rw [late]; decide)]
      refine leads_futureError rt code types ready ?_ ?_ spill head ?_ verdict
      · xgo_midway
      · go_state
      · simp only [readMemory]
    · rw [ite_eq_right (by omega)] at late
      have verdict := SanityVerdict.time (times := times) clockTime eq some
      rw [ite_eq_right far] at verdict
      xgo_run
      rw [ite_eq_left late]
      xgo_run
      xgo_return
      exact ⟨_, verdict, .pass rfl rfl⟩

end BtcLean.Impl.ISA.X86.Chain

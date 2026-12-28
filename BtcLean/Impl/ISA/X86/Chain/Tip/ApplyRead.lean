import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyBlank

/-!
  # Core's `ConnectTip` on x86-64 reads the block of the entry

  Checked claims:
  * `leads_applyRead`: the program reads the block, and it has one reference to it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e a : Word} {c k z : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {V : ChainView}
  {R ts : List (Word × Nat)} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program reads the block of the entry `e` into its record. -/
theorem leads_applyRead
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V ((a, 128) :: applyParts r) (c + units 128) mid)
    (kept : ApplyKept K T r e (a + 16#64) a u mid) (u4 : u 4 = r 4 - 1488#64)
    (u7 : u 7 = K.manager) (u6 : u 6 = a + 16#64) (u2 : u 2 = e)
    (back : readLE mid (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 1702#64)
    (live : H.block mid a 128) (blank : BlankBlock p a mid)
    (next : HeldNext p lib H C K T fs c r m k z V R ts e post) :
    Leads p lib ⟨2229008#64, u, g, mid, fs⟩ post := by
  have room : applyRoom c z = units 128 + units (48 * (z + 1)) + 40 * c := rfl
  have nonzero : a ≠ 0#64 := entry.host.live (by
    have := blank.object
    region)
  refine leads_applyCall entry (X := [(a, 128)]) (rest := applyParts r) state (.refl _)
    (by simp) u4 kept.forward back (by unfold Canonical; decide) (by omega)
    (fun V' R' calm ready => entry.calls.loads ready rfl live blank entry.known
      (.inr ((calm.2.sound entry.known).mpr entry.sound).2) u7 u6 u2)
    (fun _ _ _ _ h => h.2.1 ▸ .nil)
    fun f' q g E heap q4 saves forward copy ⟨phase, same, good⟩ state _ => ?_
  subst phase same
  replace kept := kept.copied (q := q) (by x_keeps) forward copy
  clear copy saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have threads : RV64.Span (reads p) 16514432#64 8 := entry.threads.1.shown.read
  have many : readLE heap 16514432#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  have ⟨count, value, share⟩ := state.counted entry rfl (Nat.one_lt_two_pow (by decide))
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have frame := kept.frame
  have count3 := kept.count
  x_run code'
  rw [ite_eq_right good]
  x_run code'
  rw [ite_eq_right many]
  x_run code'
  obtain ⟨twice, at_⟩ : ∃ x, x = Btcd.RiscV.storeLE 4 heap (a + 8#64)
      (BitVec.setWidth 64 (1#32 + 1#32)) := ⟨_, rfl⟩
  rw [← at_]
  have ⟨state, used, _⟩ := share twice
    (by rw [at_]; exact changes_store (fun _ _ => rfl) .refl (.head _) _)
    (by
      rw [at_]
      x_fact
      rfl)
  have slots := used.copies (applyLow r) (by simp)
  replace kept := kept.copied (q := put (put q 7 a) 4 (r 4 + 18446744073709550128#64))
    (by x_keeps) (by x_fact) slots
  clear slots used
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.drops ready rfl Nat.two_pos (by x_fact))
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
    ⟨V.active, none, some ⟨e, a + 16#64, a, 1⟩, []⟩ V (applyParts r)
      (c + units 128 + c + c) heap := state
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550168#64) (v := q 0) (by simp)
    (by region) (by region)
  obtain ⟨timed, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 heap (r 4 + 18446744073709550168#64) (q 0) := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  have ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := kept
  have kept : ApplyKept K T r e (a + 16#64) a q timed :=
    ⟨u5, u12, u13, u3, df, by rw [at_t]; x_fact, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact⟩
  clear one two three four
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) kept.forward back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
    fun q g heap q4 saves forward copy logger state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) kept.forward back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.quiet ready (by x_fact) (by x_fact) (by x_fact))
    fun q g heap q4 saves forward copy off state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  x_run code'
  rw [ite_eq_left off]
  have few : a + 16#64 ≠ 0#64 := entry.host.live (by
    have := blank.object
    region)
  exact next q _ heap (a + 16#64) a _ (by x_fact) kept few nonzero (by omega) state

end BtcLean.Impl.ISA.X86.Chain

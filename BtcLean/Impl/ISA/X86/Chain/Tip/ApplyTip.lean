import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFlush
import BtcLean.Impl.ISA.X86.Chain.Tip.TipSettle

/-!
  # Core's `ConnectTip` on x86-64 makes the block the new tip

  Checked claims:
  * `leads_applyPool`: the program removes the transactions of the block from the two pools.
  * `leads_applyTip`: the program calls `SetTip` and `UpdateTip` for the new entry.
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
  {fits : List Word → Word → Prop} {lang fs x y d e b t w mode code : Word} {c k z n : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us : List (Word × Nat)} {f : TipPhase} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program removes the transactions of the block from the pool of waiting transactions, if
there is one, and from the pool for the transactions of disconnected blocks. -/
theorem leads_applyPool
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ mode code us f W (applyParts r) n
      mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (held : f.held = applyHeld e b t) (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q g heap j, j ≤ n + 2 * c → q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ mode code us f W (applyParts r) j heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2304#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2249#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  have entry' := kept.entry
  have block := kept.block
  obtain ⟨⟨_, _, _, run⟩, _⟩ := id state
  have node := run.run.node
  have ⟨waitShown, waiting⟩ := entry.calls.waits node
  have at_ := node.chain.entries e entry.known
  have shown := at_.shown
  have height := at_.height
  have span : RV64.Span (reads p) e 152 := shown.read
  have field : RV64.Span (reads p) (e + 24#64) 4 := span.field 24 4 (by omega)
  x_run code'
  by_cases none : T.waiting = 0#64
  · rw [ite_eq_left none]
    exact next _ _ mid n (by omega) (by x_fact)
      (kept.copied (by x_keeps) (by have := kept.forward; x_fact) fun _ _ => rfl) state
  rw [ite_eq_right none]
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.clears ready held none (by x_fact) (by x_fact)
        (by x_fact; simp [BitVec.setWidth_setWidth_of_le]))
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  have q14 : q 14 = b + 80#64 := by x_fact
  clear copy pushed saves
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have pool := kept.pool
  clear chainstate block
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare entry state (by simp) (by x_fact) (by have := kept.forward; x_fact) back
    (by unfold Canonical; decide) (by omega) (fun _ _ _ ready =>
      entry.calls.forgets ready held rfl (by x_fact) (by x_fact))
    fun q g heap q4 saves forward copy _ state _ => ?_
  replace kept := kept.copied (q := q) (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  exact next q g heap _ (by omega) q4 kept state

set_option maxRecDepth 65536 in
/-- The program calls `SetTip` and `UpdateTip` for the new entry. -/
theorem leads_applyTip
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i mode code us f V (applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (coins : f.coins = V.active ++ [e]) (enough : n + 2 * c ≤ applyRoom c z)
    (next : ∀ q g heap W, q 4 = r 4 - 1480#64 → ApplyStored K T r e b t w q heap →
      W.active = V.active ++ [e] → Alike K V W →
      ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + 2 * c) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 2341#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2304#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have chainstate := kept.state
  have entry' := kept.entry
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  have ⟨top, deep⟩ := apply_callee entry (u := put (put (put (put u 14 K.state) 7 (K.state + 88#64))
    6 e) 4 (r 4 + 18446744073709550128#64)) (by x_fact)
  have chain : NextChain K V f.coins e := ⟨entry.known, .inr ⟨d, entry.last, entry.link, coins⟩⟩
  refine leads_tipSettle entry.calls.toTipCalls state.1 entry.ready.later
    (apply_stack (by x_fact)) ?link top (by have := kept.forward; unfold Forward; x_fact) deep
    entry.ready.room (by omega : n + c ≤ applyRoom c z) chain (by x_fact) (by x_fact)
    fun q g heap' W q4 saves df active alike tip settled _ => ?_
  case link =>
    rw [show _ = readLE heap (r 4 - 1488#64) 8 from congrArg (readLE heap · 8) (by x_fact), back]
    unfold Canonical; decide
  rw [show _ = readLE heap (r 4 - 1488#64) 8 from congrArg (readLE heap · 8) (by x_fact), back]
  have used : RangesKept H (applyParts r) heap heap' :=
    settled.mono fun q mem => .tail _ (List.mem_append_left _ mem)
  have after : ApplyState p lib H C K T fs r m V R ts i mode code us f W (applyParts r) (n + c)
      heap' :=
    ⟨tip, state.2.settled (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩
  replace kept := kept.copied (q := q) (by x_keeps) df fun i lt =>
    (used.copies (applyLow r) (by simp) i lt).trans (pushed i lt)
  have q4' : q 4 = r 4 - 1480#64 := by
    rw [q4]
    x_fact
  have q14 : q 14 = K.state := by x_fact
  replace active : W.active = V.active ++ [e] := active.trans coins
  clear pushed saves chainstate frame entry'
  have ⟨_, later⟩ := after.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have entry' := kept.entry
  x_run code' 2336
  have state := after.store (a := r 4 + 18446744073709550192#64) (v := K.state) (by simp)
    (by region) (by region)
  obtain ⟨again, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 heap' (r 4 + 18446744073709550192#64) K.state := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  replace kept : ApplyStored K T r e b t w q again := by
    obtain ⟨u5, u12, u13, u3, df, one, two, three, four⟩ := kept
    exact ⟨u5, u12, u13, u3, df, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact, by rw [at_t]; x_fact⟩
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame := kept.frame
  have entry' := kept.entry
  x_run code'
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  refine leads_applyBare (f' := f) (good := fun _ => True) entry state (by simp) (by x_fact)
    (by have := kept.forward; x_fact) back (by unfold Canonical; decide) (by omega)
    (fun W' _ calm ready => ?_) fun q' g' heap q4 saves forward copy _ state _ => ?_
  · have same : W'.active = V.active ++ [e] := calm.1.trans active
    exact entry.calls.reports (e := e) ready (coins.trans same.symm) (by rw [same]; simp)
      (by x_fact) (by x_fact)
  replace kept := kept.copied (q := q') (by x_keeps) forward fun i lt => (copy i lt).trans
    (pushed i lt)
  rw [show n + c + c = n + 2 * c by omega] at state
  exact next q' g' heap W q4 kept active alike state

end BtcLean.Impl.ISA.X86.Chain

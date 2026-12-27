import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyLoad

/-!
  # The block that Core's `ConnectTip` reads from a file

  Checked claims:
  * `leads_applyRead`: the program reads the block, and it has one reference to it.
  * `leads_applyFetch`: the program has a block, from the caller or from a file.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List HeldBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e s : Word} {c k z : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program reads the block from a file. For a while it has two references to the block. -/
theorem leads_applyRead
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V ((s, 168) :: applyParts r) (c + units 168) mid)
    (regs : LoadRegs K T cell r e s u) (blank : BlankBlock p s mid) (nonzero : s ≠ 0#64)
    (live : H.block mid s 168) (next : HeldNext p lib H C K T cell c r m k z V R ts e post) :
    Leads p lib ⟨1232136#64, u, mid⟩ post := by
  have room : applyRoom c z = units 168 + units (48 * (z + 1)) + 40 * c := rfl
  have stack : Owned p.readable p.writable 16 (r 2 - 1048576#64, 1048576) := entry.ready.stack
  have ⟨regs, u21, u1, u10, u11, u12⟩ := regs
  refine leads_applyCall entry (X := [(s, 168)]) (rest := applyParts r) state (.refl _) regs.1 u1
    (by decide) (by omega) (fun V' R' calm ready => entry.calls.loads ready rfl live blank
      entry.known (.inr ((calm.2.sound entry.known).mpr entry.sound).2) u10 u11 u12)
        (fun _ _ _ _ h => h.2.1 ▸ .nil) fun f' q E heap q2 saves ⟨phase, same, good⟩ state _ _
          later => ?_
  subst phase same
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs := regs.kept q2 saves
  clear saves
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  have threads := entry.threads.1.shown
  have many : readLE heap 13659328#64 8 ≠ 0#64 := by
    rw [entry.threads.1.first later 8 (Nat.le_refl 8)]
    exact entry.threads.2
  rv_run code'
  rw [ite_eq_right good]
  rv_run code'
  rw [ite_eq_right many]
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 3170#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.shares ready rfl (Nat.one_lt_two_pow (by decide)) (by rv_fact) (by rv_fact))
        fun q heap q2 saves _ state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e (s + 56#64) s q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code' 2728
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2738#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready =>
      entry.calls.drops ready rfl Nat.two_pos (by rv_fact))
        fun q heap q2 saves _ state _ _ later => ?_
  replace state : ApplyState p lib H C K T cell r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
    ⟨V.active, none, some ⟨e, s + 56#64, s, 1⟩, []⟩ V (applyParts r)
      (c + units 168 + c + c + c) heap := state
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e (s + 56#64) s q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2746#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.clock ready)
      fun q heap q2 saves _ state _ _ later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e (s + 56#64) s q := by apply_regs
  have ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := regs
  have code' := (entry.act.frozen later) .connectTip
  rv_run code'
  refine leads_applyBare entry (ret := coreRV64ConnectTipBase + 2756#64) state (by rv_fact)
    (by rv_fact; rfl) (by decide) (by omega) (fun _ _ _ ready => entry.calls.log ready)
      fun q heap q2 saves q10 state _ host later => ?_
  have q21 : q 21 = T.verdict := by rv_fact
  replace regs : ApplyRegs K T cell r e (s + 56#64) s q := by apply_regs
  have code' := (entry.act.frozen later) .connectTip
  have real : s + 56#64 ≠ 0#64 := by
    have shown := blank.object.toShown
    exact host.live (by region)
  rv_run code' 258
  exact next q heap _ _ _ regs q21 real nonzero q10 (by omega) state

/-- The program has a reference to a block of the entry, and it has asked for the time. -/
theorem leads_applyFetch
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (next : HeldNext p lib H C K T cell c r m k z V R ts e post) :
    Leads p lib ⟨coreRV64ConnectTipBase, r, m⟩ post := by
  refine leads_applyOpen entry fun u heap regs state later => ?_
  by_cases null : x = 0#64
  · exact leads_applyBlank entry state later regs null fun q heap s regs blank nonzero state _
      live => leads_applyRead entry state regs blank nonzero live next
  · exact leads_applyCached entry state later regs null next

end BtcLean.Impl.ISA.RV64.Chain

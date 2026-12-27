import BtcLean.Impl.ISA.RV64.Chain.HoldLine
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.JoinParts
import BtcLean.Impl.ISA.RV64.Chain.JoinSlots
import BtcLean.Impl.ISA.RV64.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64

/-!
  # An invalid parent in btcd's maybeAcceptBlock

  Checked claims:
  * `leads_joinRefuse`: the function returns an error if the parent has a failed check.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t sp p back' : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word}
  {m : Memory}

set_option maxRecDepth 65536 in
/-- The error value. -/
private theorem leads_joinError (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p JoinPart.image m) (types : BtcdTypes S) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, [(sp + 8#64, 128)], 2 * G.fee, m⟩ sp depth [(sp + 8#64, 128)]
      [(sp + 8#64, 128)] [] (2 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 136)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (slot : readLE m (sp + 72#64) 8 = p)
    (shown : Shown G.p.readable 1 (p, 32)) (input : Within S.I (p, 32)) :
    Leads G.p G.lib ⟨0x2d9cde#64, q, m⟩ (Reached G 0x2d9d26#64 sp m [(sp + 8#64, 128)]
      (2 * G.fee) fun q _ => q 11 = ruleErrorTable) := by
  have flag := rt.flag
  have own : Within S.I (0x51b560#64, 48) := types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := types.ruleError.read 0 8 24 (by decide)
  replace now := now.input input
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.sprintf _ _ _ [(p, 32)] 1 with q heap ⟨text, fresh, string⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .hashPointer (by region) (by region)
  go_run
  go_call rt.convT _ _ _ 24 8 with q heap ⟨fresh', error, copy⟩
  go_run 72
  exact now.reached (out := fun q _ => q 11 = ruleErrorTable) .refl (by go_side) (by go_side)
    (by go_side)

set_option maxRecDepth 65536 in
/-- The function returns an error, because the parent has a failed check. -/
theorem leads_joinRefuse (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p JoinPart.image m)
    (types : BtcdTypes S) (deep : G.deep + 512 ≤ depth)
    (run : HoldRun G V C S H ((p + 8#64, 64) :: joinFrame H) n s t l W c depth e q m)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136)) (back : readLE m H.sp 8 = back')
    (even : back'.toNat % 2 = 0) (slot : readLE m (H.sp + 72#64) 8 = S.data p + 4#64)
    {h : Hash256} (text : Text G S (S.data p + 4#64) h.bytes)
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64) (cheap : 2 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2d9cde#64, q, m⟩ fun o => o.pc = back' ∧ o.regs 2 = H.sp + 136#64 ∧
      o.regs 27 = G.thread ∧ o.regs 11 = ruleErrorTable ∧
      LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧
      ∃ q, HoldRun G V C S H (joinFrame H) n s t l W c depth 0 q o.mem := by
  have shown := text.shown
  have input := text.own
  rw [h.2] at shown input
  hold_facts
  hold_call run.stretch (rs := [(H.sp + 8#64, 128)]) (ls := [(H.sp + 8#64, 128)]) lib coins ?_ ?_
    cheap fun now => leads_joinError rt jumps parts types deep now frame run.top run.thread slot
      shown input with [q₁, heap] table
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  rw [even_target _ even]
  exact .done ⟨rfl, rfl, run.thread, by go_side, taken, q₁,
    run.less (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.RV64.Chain

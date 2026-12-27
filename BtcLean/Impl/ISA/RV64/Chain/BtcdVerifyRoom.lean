import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.RoomSlots
import BtcLean.Impl.ISA.RV64.Chain.StartSlots
import BtcLean.Impl.ISA.RV64.Chain.SwitchTypes
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts

/-!
  # btcd's verifyReorganizationValidity allocates its arrays

  Checked claims:
  * `leads_verifyRoom`: the function allocates three arrays with room for all blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n : List (Word × Nat)} {s : BestStore} {t back D L : Word} {l : List BlockHeader}
  {ds ls vs ws : List Word} {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word}
  {m : Memory}

set_option maxRecDepth 65536 in
/-- The function allocates three arrays with room for all blocks. -/
theorem leads_verifyRoom (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (types : SwitchTypes S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p VerifyPart.image m) (deep : G.deep + 512 ≤ depth)
    (run : HoldRun G V C S H [(H.sp, 408), (H.sp + 416#64, 24)] n s t l W c depth e q m)
    (slots : StartSlots H.sp back H.b D L t m)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 408))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 416#64, 24))
    (lists : SwitchLists G H.base D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ H.kept) (few : 24 * vs.length ≤ 2 ^ 32)
    (few' : 8 * ws.length ≤ 2 ^ 32) (head : q 5 = D)
    (cheap : 3 * G.fee + 64 * vs.length + 16 * ws.length ≤ e) :
    Leads G.p G.lib ⟨0x2dde8e#64, q, m⟩ fun o => o.pc = 0x2dded4#64 ∧ ∃ one two three,
      HoldRun G V C S H (verifyFrame H.sp ⟨D, L, ds, ls, vs, ws, one, two, three, back⟩)
        ((three, 8 * ws.length) :: (two, 24 * vs.length) :: (one, 8 * vs.length) :: n) s t l W c
          depth (e - (3 * G.fee + 64 * vs.length + 16 * ws.length)) o.regs o.mem ∧
      StartSlots H.sp back H.b D L t o.mem ∧
      RoomSlots H.sp ⟨D, L, ds, ls, vs, ws, one, two, three, back⟩ o.mem ∧
      Owned G.p.readable G.p.writable 8 (one, 8 * vs.length) ∧
      Owned G.p.readable G.p.writable 8 (two, 24 * vs.length) ∧
      Owned G.p.readable G.p.writable 8 (three, 8 * ws.length) := by
  obtain ⟨back, chain, down, up, place⟩ := slots
  have shownD := lists.shown _ (.head _)
  have shownL := lists.shown _ (.tail _ (.head _))
  have awayD := run.clear _ (kept _ (.head _))
  have awayL := run.clear _ (kept _ (.tail _ (.head _)))
  have sizes {heap : Memory} (same : ∀ r ∈ H.kept, Same r H.base heap) :
      readLE heap (D + 40#64) 8 = BitVec.ofNat 64 vs.length ∧
        readLE heap (L + 40#64) 8 = BitVec.ofNat 64 ws.length := by
    have now₁ := lists.same fun r mem => same r (kept r mem)
    exact ⟨by rw [now₁.one.size, now₁.one.values.length_eq],
      by rw [now₁.two.size, now₁.two.values.length_eq]⟩
  obtain ⟨full, full'⟩ := sizes run.quiet
  have type₁ : Within S.I (0x544360#64, 48) := types.block.own
  have type₂ : Within S.I (0x499900#64, 48) := types.spent.own
  have size₁ : readLE S.start 0x544360#64 8 = 8#64 := types.block.read 0 8 8 (by decide)
  have size₂ : readLE S.start 0x499900#64 8 = 24#64 := types.spent.read 0 8 24 (by decide)
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).slice rt lib coins ?_ deep 8 vs.length ?_ ?_ ?_ ?_
    (by decide) (by omega) (by omega) (by decide) ?_ ?_ with [q₁, heap] ⟨own₁, zeros₁⟩
  obtain ⟨full, full'⟩ := sizes run.quiet
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).slice rt lib coins ?_ deep 24 vs.length ?_ ?_ ?_ ?_
    (by decide) (by omega) few (by decide) ?_ ?_ with [q₂, heap] ⟨own₂, zeros₂⟩
  obtain ⟨full, full'⟩ := sizes run.quiet
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).slice rt lib coins ?_ deep 8 ws.length ?_ ?_ ?_ ?_
    (by decide) (by omega) few' (by decide) ?_ ?_ with [q₃, heap] ⟨own₃, zeros₃⟩
  go_run 70
  refine .done ⟨rfl, q₁ 10, q₂ 10, q₃ 10, ((run.scratch lib coins ?_ ?_ ?_).less (.refl _)
    (fun r mem => ⟨r, mem, .refl⟩) ?_).perm ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    own₁, own₂, own₃⟩
  all_goals hold_side
  exact (List.perm_append_comm (l₁ := [(H.sp, 408), (H.sp + 416#64, 24)])).trans
    ((List.reverse_perm [(q₃ 10, 8 * ws.length), (q₂ 10, 24 * vs.length),
      (q₁ 10, 8 * vs.length)]).append_right _)

end BtcLean.Impl.ISA.RV64.Chain

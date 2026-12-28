import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachCells
import BtcLean.Impl.ISA.RV64.Chain.AttachSlots
import BtcLean.Impl.ISA.RV64.Chain.DetachSlots
import BtcLean.Impl.ISA.RV64.Chain.Go.Note
import BtcLean.Impl.ISA.RV64.Chain.HoldCalls
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite
import BtcLean.Impl.ISA.RV64.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity keeps a block to attach

  Checked claims:
  * `leads_verifyAppend`: the function appends the block to its slice and looks up the status
    of the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x y w p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function appends the block to its slice and looks up the status of the node. -/
theorem leads_verifyAppend (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J k m)
    (cells : AttachCells H.sp y v x w m) (own₄ : Owned G.p.readable G.p.writable 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (lt : k < J.ws.length) (known : (v + 112#64, 1) ∈ s.status) :
    Leads G.p G.lib ⟨0x2e093c#64, q, m⟩ fun o => o.pc = 0x2e09c6#64 ∧ o.regs 10 = W v ∧
      HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e o.regs o.mem ∧
        VerifySlots H.sp H.b p J o.mem ∧ DetachSlots H.sp J J.vs.length o.mem ∧
        AttachSlots H.sp J (k + 1) o.mem ∧ AttachCells H.sp y v x w o.mem ∧
        Same (J.one, 8 * J.vs.length) m o.mem ∧ Same (J.two, 24 * J.vs.length) m o.mem ∧
        Spares [(J.three, 8 * J.ws.length)] [(J.three + BitVec.ofNat 64 (8 * k), 8)] m o.mem ∧
        readLE o.mem (J.three + BitVec.ofNat 64 (8 * k)) 8 = w := by
  obtain ⟨back, chain, down, up, view, room, three⟩ := slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨room₃, size₃, three'⟩ := count
  obtain ⟨element, node, cell, pointer⟩ := cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  obtain ⟨-, -, -, -, -, -, params, params', challenge, challenge', plain⟩ := id store
  have flag := rt.flag
  hold_facts
  have far : Away (J.three, 8 * J.ws.length) [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length),
    (x, 8), (H.sp, 416), (H.sp + 424#64, 24)] := by region
  have part := word_part J.three lt
  have item := word_owned own₃ lt
  have small : ¬(BitVec.ofNat 64 J.ws.length).toNat < (BitVec.ofNat 64 k + 1#64).toNat := by
    bv_omega
  have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
  obtain ⟨d, place⟩ : ∃ d, J.three + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  rw [place] at part item ⊢
  have away₁ : Away (d, 8) [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length), (x, 8),
    (H.sp, 416), (H.sp + 424#64, 24)] := fun r mem => (far r mem).mono part
  have bare : Skirts S.I [(d, 8)] := List.forall_mem_singleton.mpr fun x own hit =>
    skirts (J.three, 8 * J.ws.length) (by simp) x own (part x hit)
  have cover : Covered ((d, 8) :: (x, 8) :: verifyFrame H.sp J)
      ((x, 8) :: verifyFrame H.sp J) :=
    List.forall_mem_cons.mpr ⟨⟨_, by simp, part⟩, fun r mem => ⟨r, mem, .refl⟩⟩
  have slot : BitVec.ofNat 64 k <<< 3 + J.three = d := by bv_omega
  go_run
  rw [ite_eq_right small]
  go_run
  rw [slot]
  simp only [more] at jumps parts states ⊢
  hold_meet 0x2e098c [6 ↦ d, 7, 8 ↦ w, 10, 11, 12] with q₁ heap
  go_run 90
  refine leads_note (fun h => Spares [(J.three, 8 * J.ws.length)] [(d, 8)] m h ∧ readLE h d 8 = w)
    ⟨.store (.of_same (by region)) .refl (.head _) _, by simp only [readMemory]⟩ fun kept₁ => ?_
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).status lib coins states ?_ deep ?_ ?_ ?_
    with [q₂, heap] ok
  refine .done ⟨rfl, ok, run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, kept₁.1.same ?three, (Same.read ?three part).trans kept₁.2⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain

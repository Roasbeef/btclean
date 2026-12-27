import BtcLean.Impl.ISA.X86.Chain.AttachCells
import BtcLean.Impl.ISA.X86.Chain.AttachSlots
import BtcLean.Impl.ISA.X86.Chain.DetachSlots
import BtcLean.Impl.ISA.X86.Chain.Go.Note
import BtcLean.Impl.ISA.X86.Chain.HoldCalls
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite
import BtcLean.Impl.ISA.X86.Chain.VerifySlots

/-!
  # btcd's verifyReorganizationValidity keeps a block to attach on x86-64

  Checked claims:
  * `leads_verifyAppend`: the function appends the block to its slice and looks up the status
    of the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView word_owned word_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x y w p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function appends the block to its slice and looks up the status of the node. -/
theorem leads_verifyAppend (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (count : AttachSlots H.sp J k m)
    (cells : AttachCells H.sp y v x w m) (own₄ : Owned (reads G.p) (writes G.p) 8 (x, 8))
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (lt : k < J.ws.length) (known : (v + 112#64, 1) ∈ s.status) :
    Leads G.p G.lib ⟨0x7a6f18#64, q, o, m, fs⟩ fun out => out.pc = 0x7a6fb1#64 ∧ out.fsBase = fs ∧
      out.regs 0 = W v ∧
      HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachSlots H.sp J J.vs.length out.mem ∧
        AttachSlots H.sp J (k + 1) out.mem ∧ AttachCells H.sp y v x w out.mem ∧
        Same (J.one, 8 * J.vs.length) m out.mem ∧ Same (J.two, 24 * J.vs.length) m out.mem ∧
        Spares [(J.three, 8 * J.ws.length)] [(J.three + BitVec.ofNat 64 (8 * k), 8)] m out.mem ∧
        readLE out.mem (J.three + BitVec.ofNat 64 (8 * k)) 8 = w := by
  obtain ⟨back, base, chain, down, up, view, room, three⟩ := slots
  obtain ⟨room₁, size₁, one, room₂, size₂, two⟩ := loop
  obtain ⟨room₃, size₃, three'⟩ := count
  obtain ⟨element, node, cell, pointer⟩ := cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  have flag := rt.flag
  xhold_facts
  have far : Away (J.three, 8 * J.ws.length) [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length),
    (x, 8), (H.sp, 408), (H.sp + 408#64, 48)] := by region
  have part := word_part J.three lt
  have item := word_owned own₃ lt
  have small : ¬(BitVec.ofNat 64 J.ws.length).toNat < (BitVec.ofNat 64 k + 1#64).toNat := by
    bv_omega
  have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
  obtain ⟨d, place⟩ : ∃ d, J.three + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  rw [place] at part item ⊢
  have away₁ : Away (d, 8) [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length), (x, 8),
    (H.sp, 408), (H.sp + 408#64, 48)] := fun r mem => (far r mem).mono part
  have bare : Skirts S.I [(d, 8)] := List.forall_mem_singleton.mpr fun x own hit =>
    skirts (J.three, 8 * J.ws.length) (by simp) x own (part x hit)
  have cover : Covered ((d, 8) :: (x, 8) :: verifyFrame H.sp J)
      ((x, 8) :: verifyFrame H.sp J) :=
    List.forall_mem_cons.mpr ⟨⟨_, by simp, part⟩, fun r mem => ⟨r, mem, .refl⟩⟩
  have slot : J.three + ((BitVec.ofNat 64 k + 1#64) <<< 3 + 18446744073709551608#64) = d := by
    bv_omega
  xgo_run
  rw [ite_eq_right small]
  xgo_run
  xhold_meet 0x7a6f80 [0, 3, 6 ↦ w] with q₁ heap
  xgo_run 125
  rw [slot] at parts states ⊢
  refine leads_note (fun h => Spares [(J.three, 8 * J.ws.length)] [(d, 8)] m h ∧ readLE h d 8 = w)
    ⟨.store (.of_same (by region)) .refl (.head _) _, by simp only [readMemory]⟩ fun kept₁ => ?_
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).status lib coins states ?_ deep ?_ ?_
    with [q₂, g₂, heap] ok
  refine .done ⟨rfl, rfl, ok, run.stores lib coins ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, kept₁.1.same ?three, (Same.read ?three part).trans kept₁.2⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain

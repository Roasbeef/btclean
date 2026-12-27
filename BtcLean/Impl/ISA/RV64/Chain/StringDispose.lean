import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # Returning a string of Core on RV64

  Checked claims:
  * `leads_dispose`: `_M_dispose` returns the block of a string.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {cell : Word} {n : Nat} {bs : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- `_M_dispose` returns the block of the string at A0. -/
theorem leads_dispose (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4128#64, 4128))
    (object : Shown p.readable 8 (r 10, 32)) (taken : H.Owned m (r 2 - 4128#64) 4128)
    (gap : Apart (r 2 - 4128#64, 4128) (r 10, 32))
    (text : StringAt p H (r 10) n bs m) :
    Leads p lib ⟨coreRV64StringDisposeBase, r, m⟩
      (Handed H ⟨coreRV64StringDisposeBase, r, m⟩ (bs ++ [(r 2 - 4128#64, 4128)])
        fun _ heap => Since H bs [(r 2 - 4128#64, 4128)] 0 m heap) := by
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  obtain ⟨size, d, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, own, live,
    off⟩⟩ := text
  · subst none at_
    have code' := code .stringDispose
    rv_run code'
    rv_run code'
    rv_run code'
    refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) ?_ ?_
    · refine .changes ?_ (by simpa using taken)
      rw [List.nil_append]
      region
    · exact .changes (by region) (by simpa using taken)
  · subst one
    have ne := heap_outside off
    have code' := code .stringDispose
    rv_run code'
    refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
    rv_run code'
    rv_run code'
    refine leads_pause (known := fun mid => Changes [(r 2 - 4128#64, 4128)] m mid)
      (by region) ?_
    intro mid old
    obtain ⟨sameTaken, sameBlock, _⟩ := Heap.same old (by simpa using taken)
    refine (leads_delete (n := cap + 1) cover (by simpa only [↓readPut] using link)
      ?_ ?_ ?_ ?_).mono ?_
    · simp only [↓readPut]
      region
    · simp only [↓readPut]
      rw [BitVec.ofNat_add]
    · unfold largeLimit at small
      omega
    · simp only [↓readPut]
      rwa [sameBlock]
    rintro ⟨_, q, heap⟩ ⟨⟨pc, top, kept⟩, _, release⟩
    dsimp only at pc kept release
    simp only [↓readPut] at pc release
    subst pc
    have since : Since H [(d, cap + 1)] [(r 2 - 4128#64, 4128)] 0 m heap :=
      (Since.changes old (by simpa using taken)).before (.release release)
        (by simpa using by region)
    exact ⟨⟨rfl, top.trans (by simp only [↓readPut]), fun j mem =>
      (kept j mem).trans ((by rv_keeps : Keeps CoreSha.saved _ r) j mem)⟩,
      since.keeps, since⟩

end BtcLean.Impl.ISA.RV64.Chain

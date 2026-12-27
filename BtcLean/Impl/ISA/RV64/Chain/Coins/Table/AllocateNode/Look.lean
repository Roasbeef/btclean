import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The unused end of the last chunk of a coin cache

Checked claims:

* `nodeLook`: the function can cut a cell off the unused end, or the end is a free cell and the
  function goes on to the request for a new chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P a cell : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {m heap : Memory} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- No cell of 120 bytes is free. -/
theorem nodeLook (site : NodeSite p lib H P a o cells free rest links chunks cell r m)
    (frame : NodeFrame p lib H cell [] 0 r u m heap) (u8 : u 8 = P)
    (pooled : PoolAt p H P cells free rest links chunks heap)
    (ready : ∀ w out, NodeReady p lib H P cells free rest links chunks cell rest r w m out →
      Leads p lib ⟨coreRV64AllocateNodeBase + 180#64, w, out⟩ post)
    (short : ∀ w out, NodeFrame p lib H cell (poolIdle P free rest links) 0 r w m out → w 8 = P →
      (∃ free' rest', PoolHeld p H P cells free' rest' links chunks out) →
      Leads p lib ⟨coreRV64AllocateNodeBase + 200#64, w, out⟩ post) :
    Leads p lib ⟨coreRV64AllocateNodeBase + 166#64, u, heap⟩ post := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u2, kept, u18, u9, s1, s8, s9, s18, sg, since⟩ := id frame
  have object := pooled.object
  have own := pooled.cell (.head _)
  have gap := pooled.beside (.head _) _ (.head _)
  have first := pooled.start
  have last := pooled.stop
  have whole := pooled.whole
  have small := pooled.short
  obtain ⟨y, n⟩ := rest
  dsimp only at first last whole small own gap
  have wide : NodeFrame p lib H cell (poolIdle P free (y, n) links) 0 r u m heap :=
    { frame with since := since.parts (by simp [Part.refl]) }
  replace wide := fun _ : Unit => wide
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  rv_run code' 180 200
  have sum : y + BitVec.ofNat 64 n - y = BitVec.ofNat 64 n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value : (BitVec.ofNat 64 n).toInt = n := by
    have eq : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), eq]
  rw [sum, value]
  refine leads_branch (fun few => ?_) fun many => ?_
  · replace few : n ≤ 119 := by omega
    rv_run code' 180 200
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine short _ _ ((wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_) ?_
        ⟨_, _, pooled.toPoolHeld⟩
      · rv_keeps
      · rv_fact
    · obtain ⟨i, rfl⟩ : ∃ i, n = 8 * i := ⟨n / 8, by omega⟩
      have pos : 0 < i := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
      have lt : i < 19 := by omega
      have mask : BitVec.ofNat 64 (8 * i) &&& 18446744073709551608#64 = BitVec.ofNat 64
          (8 * i) := by
        clear * - lt
        revert i
        decide
      obtain ⟨z, eq⟩ : ∃ z, BitVec.ofNat 64 (8 * i) + P = z := ⟨_, rfl⟩
      have head : z + 32#64 = (headOf P i).1 := by
        rw [← eq, BitVec.add_comm _ P, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
      have slot : Owned p.readable p.writable 8 (z + 32#64, 8) := by
        rw [head]
        exact pooled.head_owned lt
      have front : Owned p.readable p.writable 8 (y, 8) :=
        ⟨⟨own.1.aligned, by simpa using own.1.read.field 0 8 (by omega)⟩,
          by simpa using own.1.write.field 0 8 (by omega)⟩
      have near : Part (z + 32#64, 8) (P, 200) := by
        rw [head]
        exact part_slice (by omega)
      have away : Apart (z + 32#64, 8) (y, 8) := (gap.mono near).mono_right (.head (by omega))
      rv_run code' 194
      rw [mask, eq]
      rv_run code' 200
      refine leads_pause (known := fun out => Changes [(z + 32#64, 8), (y, 8)] heap out ∧
        readLE out y 8 = readLE heap (z + 32#64) 8 ∧ readLE out (z + 32#64) 8 = y) ?_ ?_
      · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
      rintro out ⟨changes, link, now⟩
      rw [head] at changes link now near
      obtain ⟨idle, step, same⟩ := pooled.spared pos lt changes link now
      have low : Part (y, 8) (y, 8 * i) := .head (by omega)
      have inside : ∀ q ∈ [headOf P i, (y, 8)], ∃ c ∈ poolIdle P free (y, 8 * i) links,
          Part q c := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, near⟩, ⟨_, by simp [poolIdle], low⟩⟩
      refine short _ _ ((wide ()).after taken same step ?_ (fun q mem => .inl ?_) ?_) ?_
        ⟨_, _, idle⟩
      · have frame : Part (r 2 - 48#64, 48) (r 2 - 4144#64, 4144) := by region
        have clear := pooled.off (.head _) site.stackOff
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((off.mono frame).mono_right near).symm, ((clear.mono frame).mono_right low).symm⟩
      · obtain ⟨c, mem, part⟩ := inside q mem
        exact ⟨c, .tail _ mem, part⟩
      · rv_keeps
      · rv_fact
  · replace many : 120 ≤ n := by omega
    refine ready _ _ ⟨{ (wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_ with
      since := (wide ()).since.less (by omega) }, ?_, ?_, many, ⟨_, _, _, pooled, .refl⟩,
      .inl ⟨_, by simp [poolIdle], .refl⟩⟩
    · rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain

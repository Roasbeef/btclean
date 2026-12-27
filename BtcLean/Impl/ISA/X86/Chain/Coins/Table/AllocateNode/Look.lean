import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.TimeArray
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Site

/-!
# The unused end of the last chunk of a coin cache on x86-64

Checked claims:

* `nodeLook`: the function can cut a cell off the unused end, or the end is a free cell and the
  function goes on to the request for a new chunk.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt PoolHeld Since headOf one_since part_slice poolIdle
  poolParts shift_three taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P a fs : Word} {o : OutPoint}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {r u : Nat → Word} {g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- No cell of 120 bytes is free. -/
theorem nodeLook (site : NodeSite p lib H P a o cells free rest links chunks fs r m)
    (frame : NodeFrame p lib H P fs [] 0 r u m heap)
    (pooled : PoolAt (user p) H P cells free rest links chunks heap) {post : State → Prop}
    (ready : ∀ w g out, NodeReady p lib H P fs cells free rest links chunks rest r w m out →
      Leads p lib ⟨coreAMD64AllocateNodeBase + 175#64, w, g, out, fs⟩ post)
    (short : ∀ w g out, NodeFrame p lib H P fs (poolIdle P free rest links) 0 r w m out →
      (∃ free' rest', PoolHeld (user p) H P cells free' rest' links chunks out) →
      Leads p lib ⟨coreAMD64AllocateNodeBase + 214#64, w, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64AllocateNodeBase + 152#64, u, g, heap, fs⟩ post := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u3, u4, kept, u5, df, back, s5, s3, sg, since⟩ := id frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have own := pooled.cell (.head _)
  have gap := pooled.beside (.head _) _ (.head _)
  have first := pooled.start
  have last := pooled.stop
  have whole := pooled.whole
  have small := pooled.short
  obtain ⟨y, n⟩ := rest
  dsimp only at first last whole small own gap
  have wide : NodeFrame p lib H P fs (poolIdle P free (y, n) links) 0 r u m heap :=
    { frame with since := since.parts (by simp [Part.refl]) }
  replace wide := fun _ : Unit => wide
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateNode
  x_run code' 175 214
  have sum : y + BitVec.ofNat 64 n - y = BitVec.ofNat 64 n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value : (BitVec.ofNat 64 n).toInt = n := by
    have eq : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), eq]
  rw [sum, value]
  refine leads_branch (fun few => ?_) fun many => ?_
  · replace few : n ≤ 119 := by omega
    x_run code' 175 214
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine short _ _ _ ((wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_ ?_)
        ⟨_, _, pooled.toPoolHeld⟩
      · x_keeps
      · x_fact
    · obtain ⟨i, rfl⟩ : ∃ i, n = 8 * i := ⟨n / 8, by omega⟩
      have pos : 0 < i := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
      have lt : i < 19 := by omega
      have shift : BitVec.ofNat 64 (8 * i) >>> 3 = BitVec.ofNat 64 i := by
        clear * - lt
        revert i
        decide
      have slot : Owned (reads p) (writes p) 8 (headOf P i) := pooled.head_owned lt
      have front : Owned (reads p) (writes p) 8 (y, 8) :=
        ⟨⟨own.1.aligned, by simpa using own.1.read.field 0 8 (by omega)⟩,
          by simpa using own.1.write.field 0 8 (by omega)⟩
      x_run code' 214
      have head : P + (BitVec.ofNat 64 (8 * i) >>> 3 <<< 3 + 32#64) = (headOf P i).1 := by
        rw [shift, shift_three, ← BitVec.ofNat_add, Nat.add_comm]
      have near : Part (headOf P i) (P, 200) := part_slice (by omega)
      have away : Apart (headOf P i) (y, 8) := (gap.mono near).mono_right (.head (by omega))
      rw [head]
      refine leads_pause (known := fun out => Changes [headOf P i, (y, 8)] heap out ∧
        readLE out y 8 = readLE heap (headOf P i).1 8 ∧ readLE out (headOf P i).1 8 = y) ?_ ?_
      · refine ⟨?_, by x_fact, ?_⟩
        · simp only [headOf]
          region
        · x_fact
          simp only [BitVec.setWidth_eq, BitVec.ushiftRight_zero]
      rintro out ⟨changes, link, now⟩
      obtain ⟨idle, step, same⟩ := pooled.spared pos lt changes link now
      have low : Part (y, 8) (y, 8 * i) := .head (by omega)
      have inside : ∀ q ∈ [headOf P i, (y, 8)],
          ∃ c ∈ poolIdle P free (y, 8 * i) links, Part q c := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, near⟩, ⟨_, by simp [poolIdle], low⟩⟩
      refine short _ _ _ ((wide ()).after taken same step ?_ (fun q mem => .inl ?_) ?_ ?_)
        ⟨_, _, idle⟩
      · have clear := pooled.off (.head _) site.stackOff
        have frame48 : Part (r 4 - 40#64, 48) (r 4 - 4152#64, 4160) := by region
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((off.mono frame48).mono_right near).symm,
          ((clear.mono frame48).mono_right low).symm⟩
      · obtain ⟨c, mem, part⟩ := inside q mem
        exact ⟨c, .tail _ mem, part⟩
      · x_keeps
      · x_fact
  · replace many : 120 ≤ n := by omega
    refine ready _ _ _ ⟨{ (wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_ ?_ with
      since := (wide ()).since.less (by omega) }, ?_, many, ⟨_, _, _, pooled, .refl⟩,
      .inl ⟨_, by simp [poolIdle], .refl⟩⟩
    · x_keeps
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain

import BtcLean.Impl.ISA.RV64.OpCheckSigOperands
import BtcLean.Impl.ISA.RV64.OpCheckSigPopped
import BtcLean.Impl.ISA.RV64.DeletionSite

/-!
  # The RV64 CHECKSIG opcode takes both operands off the main stack

  Checked claims:
  * Both calls of nipN return, and the opcode holds the key and the signature.
  * The writes stay in the two frames, the argument slots and the depth word.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {low main : Word} {c : Call} {keyLen sigLen d : Nat} {s : State}
  {m : Memory} {a value len cap : Word} {post : State → Prop}

/-- A finite return reaches its conclusion. -/
theorem returns_arrive (h : Returns p s post) : CheckedArrives p s post := by
  obtain ⟨before, after, path, _, last, done⟩ := h
  exact ⟨after, path.tail last, done⟩

/-- A slice header in a clear range survives. -/
private theorem slice_kept {rs : List (Word × Nat)} {heap : Memory} (h : Changes rs m heap)
    (gap : Clear rs a 24) (slice : SliceAt m a value len cap) : SliceAt heap a value len cap :=
  ⟨(h.read (gap.field 0 8 (by decide))).trans slice.1,
    (h.read (gap.field 8 8 (by decide))).trans slice.2.1,
    (h.read (gap.field 16 8 (by decide))).trans slice.2.2⟩

/-- The two written ranges. -/
private abbrev written (low vm : Word) : List (Word × Nat) := [(low, 1240), (vm + 296, 8)]

private theorem spills_change {vm link : Word} :
    Changes [(low, 1240)] m (checkSpills m (low + 136) link vm) :=
  ((Changes.store (off := 136) (.head _) (by decide) (by simp) _ _).trans
    (.store (off := 1232) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)).trans
    (.store (off := 856) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)

private theorem nip_change {vm ra : Word} {k : Nat} :
    Changes (written low vm) m (nippedAt m low (vm + 288) ra k) :=
  (Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
    (.store (off := 0) (.tail _ (.head _)) (by decide) (by simp [BitVec.add_assoc]) _ _)

private theorem key_change :
    Changes [(low, 1240)] m (keySaved m (low + 136) a value len) :=
  ((Changes.store (off := 536) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _).trans
    (.store (off := 504) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)).trans
    (.store (off := 560) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)

private theorem signature_change :
    Changes [(low, 1240)] m (signatureSaved m (low + 136) a value len) :=
  ((Changes.store (off := 512) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _).trans
    (.store (off := 552) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)).trans
    (.store (off := 496) (.head _) (by decide) (by simp [BitVec.add_assoc]) _ _)

/-- A call of nipN spares the saved words of the opcode. -/
private theorem nip_frame {vm ra x : Word} {k : Nat} (apart : DisjointRead low 1240 vm 440)
    (fits : 136 + x.toNat + 8 ≤ 1240) :
    readLE (nippedAt m low (vm + 288) ra k) (low + 136 + x) 8 = readLE m (low + 136 + x) 8 := by
  have form : low + 136 + x = low + BitVec.ofNat 64 (136 + x.toNat) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have depth : DisjointRead (vm + 288 + 8) 8 (low + 136 + x) 8 := by
    rw [form, BitVec.add_assoc]
    exact (apart.flip.storeField 296 8 (by decide)).field _ 8 fits
  unfold nippedAt
  rw [depth.read_store, form, DisjointRead.read_field]
  intro i
  have small := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change 8 ≤ _
  have zero : (0 : Word).toNat = 0 := rfl
  omega

/-- The opcode calls nipN for the key and for the signature, and it saves both
slices. -/
theorem Operands.pops (ops : Operands p low main c keyLen sigLen d s) :
    CheckedArrives p s (Popped low c keyLen sigLen d s.mem) := by
  obtain ⟨pc, r, m⟩ := s
  obtain ⟨start, ⟨link, top, thread, arg⟩, outer, ⟨⟨image, ex⟩, nip, nipEx⟩, ⟨aligned, write, read⟩,
    ⟨guard, spare, room⟩, ⟨engineAlign, engine, update, apart⟩, bound, header, ⟨keyAt, sigAt⟩,
    slots⟩ := ops
  dsimp only at start link top thread arg outer image nip room header keyAt sigAt
  subst pc
  have fits := write.1
  have at_ (k : Nat) (lt : k ≤ 1240) (small : 0 < 1240 - k ∨ low.toNat + 1240 < 2 ^ 64) :
      (low + word k).toNat = low.toNat + k := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have spAlign : (low + 136).toNat % 8 = 0 := by
    have := at_ 136 (by decide) (.inl (by decide))
    change (low + 136).toNat = _ at this
    omega
  have base (x : Nat) : low + 136 + BitVec.ofNat 64 x = low + BitVec.ofNat 64 (136 + x) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have frameWrite : Span p.writable (low + 136) 1104 := write.field 136 1104 (by decide)
  have frameRead : Span p.readable (low + 136) 1104 := read.field 136 1104 (by decide)
  have code := Deletion.codeApart write ex.2
  have codeClear : Clear (written low c.vm) btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact code
    · obtain rfl := List.mem_singleton.mp mem
      exact Deletion.codeApart update ex.2
  have nipCode := Deletion.codeApart write nipEx.2
  have nipClear : Clear (written low c.vm) btcdRV64NipNBase btcdRV64NipN.size := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact nipCode
    · obtain rfl := List.mem_singleton.mp mem
      exact Deletion.codeApart update nipEx.2
  have away := apart.field 288 24 (by decide)
  have vm1 : DataAccess p.readable c.vm 1 := ⟨Nat.mod_one _, by
    simpa using engine.field 0 1 (by decide)⟩
  have gate (heap : Memory) (same : Changes (written low c.vm) m heap) :
      (readLE heap (c.thread + 16) 8).toNat < low.toNat := by
    rwa [same.read spare]
  have lowFrame : (low + 128).toNat = low.toNat + 128 := at_ 128 (by decide) (.inl (by decide))
  have highFrame : (low + 136 + 128).toNat = low.toNat + 264 := by
    rw [BitVec.add_assoc]
    exact at_ 264 (by decide) (.inl (by decide))
  -- The prologue and the call for the key.
  have enter := enterCheckSig (r := r) (sp := low + 136) (vm := c.vm) image ex
    (code.storeField 136 1104 (by decide)) frameWrite spAlign
    (by rw [top, BitVec.add_assoc]; rfl) (by rw [thread]; exact guard)
    (by have := gate m .refl; rw [thread]; omega) arg vm1
  obtain ⟨⟨pc, r1, m1⟩, path1, pc1, link1, top1, thread1, ptr1, zero1, mem1⟩ := enter
  dsimp only at pc1 link1 top1 thread1 ptr1 zero1 mem1
  subst pc1
  have only1 : Changes [(low, 1240)] m m1 := mem1 ▸ spills_change
  have goroutine1 := thread1.trans thread
  have update8 : DataAccess p.writable (c.vm + 288 + 8) 8 := by
    refine ⟨?_, by rw [BitVec.add_assoc]; exact update⟩
    have := engine.1
    rw [BitVec.add_assoc]
    change (c.vm + BitVec.ofNat 64 296).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have align288 : (c.vm + 288).toNat % 8 = 0 := by
    have := engine.1
    change (c.vm + BitVec.ofNat 64 288).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have headerRead : Span p.readable (c.vm + 288) 24 := engine.field 288 24 (by decide)
  have lowLink : DataAccess p.readable low 8 := ⟨aligned, by
    simpa using read.field 0 8 (by decide)⟩
  have nipWrite : Span p.writable low 136 := by simpa using write.field 0 136 (by decide)
  have nipSafe : DisjointRead low 136 btcdRV64NipNBase btcdRV64NipN.size := by
    simpa using nipCode.storeField 0 136 (by decide)
  have nipHeader : DisjointRead low 136 (c.vm + 288) 24 := by
    simpa using away.storeField 0 136 (by decide)
  have nipSlot (j : Nat) (lo : d ≤ j) (hi : j ≤ d + 1) :
      DisjointRead low 136 (StackPush.slot main j) 24 := by
    have gap : DisjointRead low 1240 (StackPush.slot main j) 24 := (slots j lo hi).2.2 _ (.head _)
    simpa using gap.storeField 0 136 (by decide)
  have widen {m heap : Memory} (h : Changes [(low, 1240)] m heap) :
      Changes (written low c.vm) m heap := h.mono (by simp)
  have baseClear : Clear (written low c.vm) (c.vm + 288) 8 := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa using away.field 0 8 (by decide)
    · obtain rfl := List.mem_singleton.mp mem
      exact DisjointRead.atOffsets (width := 8) (count := 8) (dst := 296) (src := 288) c.vm
        (by decide)
  have depthClear : Clear [(low, 1240)] (c.vm + 288 + 8) 8 :=
    .single (away.field 8 8 (by decide))
  have step1 := widen only1
  have base0 : readLE m (c.vm + 288) 8 = main := by simpa using header.1
  -- The first call of nipN returns the key.
  have pop1 := returns_arrive (nipTop (r := r1) (d := d + 1) (main := main) (vm := c.vm + 288)
    (by omega) (only1.mapped (.single nipCode) nip) nipEx nipSafe nipWrite aligned lowLink
    (by rw [top1]) (by rw [goroutine1]; exact guard)
    (by have := gate m1 step1; rw [goroutine1]; omega) headerRead align288 update8
    (slots _ (by omega) (le_refl _)).1 (slots _ (by omega) (le_refl _)).2.1 nipHeader
    (nipSlot _ (by omega) (le_refl _)) ptr1 zero1 (by rw [link1]; decide)
    ((step1.read baseClear).trans base0) ((only1.read depthClear).trans header.2.1)
    (slice_kept step1 (slots _ (by omega) (le_refl _)).2.2 keyAt))
  obtain ⟨⟨pc, r2, m2⟩, path2, pc2, top2, thread2, mem2, ptr2, len2, cap2, nil2, -⟩ := pop1
  dsimp only at pc2 top2 thread2 mem2 ptr2 len2 cap2 nil2
  rw [link1] at pc2 mem2
  subst pc2
  have step2 : Changes (written low c.vm) m m2 := step1.trans (mem2 ▸ nip_change)
  have goroutine2 := thread2.trans goroutine1
  have word1 (x : Word) (fit : 136 + x.toNat + 8 ≤ 1240) :
      readLE m2 (low + 136 + x) 8 = readLE m1 (low + 136 + x) 8 := by
    rw [mem2]
    exact nip_frame apart fit
  have pointer : readLE m2 (low + 136 + 720) 8 = c.vm + 288 := by
    rw [word1 720 (by decide), mem1]
    exact Scan.read_eight _ _ _
  -- The opcode saves the key slice and asks for the signature.
  have next := callSignaturePop (r := r2) (sp := low + 136) (vm := c.vm)
    (step2.mapped codeClear image) ex (code.storeField 136 1056 (by decide))
    (write.field 136 1056 (by decide)) spAlign (top2.trans top1) nil2
    ⟨by
      have := at_ 856 (by decide) (.inl (by decide))
      rw [BitVec.add_assoc]
      change (low + word 856).toNat % 8 = 0
      omega, by simpa using frameRead.field 720 8 (by decide)⟩ pointer
  obtain ⟨⟨pc, r3, m3⟩, path3, pc3, link3, top3, thread3, ptr3, zero3, mem3⟩ := next
  dsimp only at pc3 link3 top3 thread3 ptr3 zero3 mem3
  subst pc3
  rw [ptr2, len2, cap2] at mem3
  have only3 : Changes [(low, 1240)] m2 m3 := mem3 ▸ key_change
  have step3 := step2.trans (widen only3)
  have goroutine3 := thread3.trans goroutine2
  have depth2 : readLE m2 (c.vm + 288 + 8) 8 = word (d + 1) := by
    rw [mem2]
    exact Scan.read_eight _ _ _
  -- The second call of nipN returns the signature.
  have pop2 := returns_arrive (nipTop (r := r3) (d := d) (main := main) (vm := c.vm + 288)
    (by omega) (step3.mapped nipClear nip) nipEx nipSafe nipWrite aligned lowLink
    (by rw [top3]) (by rw [goroutine3]; exact guard)
    (by have := gate m3 step3; rw [goroutine3]; omega) headerRead align288 update8
    (slots _ (le_refl _) (by omega)).1 (slots _ (le_refl _) (by omega)).2.1 nipHeader
    (nipSlot _ (le_refl _) (by omega)) ptr3 zero3 (by rw [link3]; decide)
    ((step3.read baseClear).trans base0) ((only3.read depthClear).trans depth2)
    (slice_kept step3 (slots _ (le_refl _) (by omega)).2.2 sigAt))
  obtain ⟨⟨pc, r4, m4⟩, path4, pc4, top4, thread4, mem4, ptr4, len4, cap4, nil4, -⟩ := pop2
  dsimp only at pc4 top4 thread4 mem4 ptr4 len4 cap4 nil4
  rw [link3] at pc4 mem4
  subst pc4
  have step4 : Changes (written low c.vm) m m4 := step3.trans (mem4 ▸ nip_change)
  have word3 (x : Word) (fit : 136 + x.toNat + 8 ≤ 1240) :
      readLE m4 (low + 136 + x) 8 = readLE m3 (low + 136 + x) 8 := by
    rw [mem4]
    exact nip_frame apart fit
  have engineAt : readLE m4 (low + 136 + 1096) 8 = c.vm := by
    rw [word3 1096 (by decide), mem3]
    unfold keySaved
    simp (disch := decide) only [DisjointRead.read_field]
    rw [word1 1096 (by decide), mem1]
    unfold checkSpills
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  -- The opcode saves the signature slice and loads its engine.
  have last := saveSignature (r := r4) (sp := low + 136) (vm := c.vm)
    (step4.mapped codeClear image) ex (code.storeField 136 1056 (by decide))
    (write.field 136 1056 (by decide)) spAlign (top4.trans top3) nil4
    ⟨by
      have := at_ 1232 (by decide) (.inl (by decide))
      rw [BitVec.add_assoc]
      change (low + word 1232).toNat % 8 = 0
      omega, by simpa using frameRead.field 1096 8 (by decide)⟩ engineAt
  obtain ⟨⟨pc, r5, m5⟩, path5, pc5, top5, thread5, engine5, ptr5, len5, cap5, mem5⟩ := last
  dsimp only at pc5 top5 thread5 engine5 ptr5 len5 cap5 mem5
  rw [ptr4, len4, cap4] at mem5
  have only5 : Changes [(low, 1240)] m4 m5 := mem5 ▸ signature_change
  have saved4 (x v : Word) (fit : 136 + x.toNat + 8 ≤ 1240)
      (at3 : readLE m3 (low + 136 + x) 8 = v) : readLE m4 (low + 136 + x) 8 = v :=
    (word3 x fit).trans at3
  refine ⟨_, ((((path1.trans path2).trans path3).trans path4).trans path5), ⟨pc5, top5,
    thread5.trans (thread4.trans goroutine3), engine5, ptr5.trans ptr4, len5.trans len4,
    cap5.trans cap4⟩, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun x away => ?_⟩
  · have at1 : readLE m1 (low + 136 + 0) 8 = c.back := by
      rw [mem1, link]
      unfold checkSpills
      simp (disch := decide) only [DisjointRead.read_field]
      exact Scan.read_eight _ _ _
    have at3 : readLE m3 (low + 136 + 0) 8 = c.back := by
      rw [mem3]
      unfold keySaved
      simp (disch := decide) only [DisjointRead.read_field]
      exact (word1 0 (by decide)).trans at1
    have at5 : readLE m5 (low + 136 + 0) 8 = c.back := by
      rw [mem5]
      unfold signatureSaved
      simp (disch := decide) only [DisjointRead.read_field]
      exact saved4 0 _ (by decide) at3
    rwa [show low + 136 + 0 = low + 136 from BitVec.add_zero _] at at5
  · rw [mem5]
    exact Scan.read_eight _ _ _
  · rw [mem5]
    unfold signatureSaved
    simp (disch := decide) only [DisjointRead.read_field]
    refine saved4 424 _ (by decide) ?_
    rw [mem3]
    exact Scan.read_eight _ _ _
  · rw [mem5]
    unfold signatureSaved
    simp (disch := decide) only [DisjointRead.read_field]
    refine saved4 368 _ (by decide) ?_
    rw [mem3]
    unfold keySaved
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · rw [mem5]
    unfold signatureSaved
    simp (disch := decide) only [DisjointRead.read_field]
    refine saved4 400 _ (by decide) ?_
    rw [mem3]
    unfold keySaved
    simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · have at1 : readLE m1 (low + 136 + 1056) 8 = c.outer := by
      rw [mem1]
      unfold checkSpills
      simp (disch := decide) only [DisjointRead.read_field]
      rw [BitVec.add_assoc]
      exact outer
    have at3 : readLE m3 (low + 136 + 1056) 8 = c.outer := by
      rw [mem3]
      unfold keySaved
      simp (disch := decide) only [DisjointRead.read_field]
      exact (word1 1056 (by decide)).trans at1
    rw [mem5]
    unfold signatureSaved
    simp (disch := decide) only [DisjointRead.read_field]
    exact saved4 1056 _ (by decide) at3
  · rw [mem5]
    unfold signatureSaved
    simp (disch := decide) only [DisjointRead.read_field]
    refine saved4 1096 _ (by decide) ?_
    rw [← word3 1096 (by decide)]
    exact engineAt
  change m5 x = storeLE 8 m (c.vm + 296) (word d) x
  by_cases inside : (x - (c.vm + 296)).toNat < 8
  · have same : m5 x = m4 x := only5 x fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact away
    have place : c.vm + 288 + 8 = c.vm + 296 := by rw [BitVec.add_assoc]; rfl
    rw [same, mem4, nippedAt, place]
    simp only [storeLE, ite_eq_left inside]
  · have same : m5 x = m x := (step4.trans (widen only5)) x fun r mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away
      · obtain rfl := List.mem_singleton.mp mem
        exact Nat.le_of_not_lt inside
    rw [same]
    simp only [storeLE, ite_eq_right inside]

end BtcLean.Impl.ISA.RV64.OpCheckSig

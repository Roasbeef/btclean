import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.X86.CheckSigCopyRequest

/-!
  # The private script code of x86-64 EvalChecksig

  The helper works on its own copy of the script code. The caller passes
  any range of up to 32 KiB. The copy lives inside the frame or in a
  heap block, and the later code sees only a script object.

  Checked claims:
  * The object at +48 holds the script code at +504.
  * A script of more than 28 bytes adds one heap block.
  * No byte outside the frame's slots and the stack below it changes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {mine : List (Word × Nat)} {k n : Nat} {g : Nat → Word} {s : State}
  {post : State → Prop} {sp fs data : Word} {code : List UInt8}

/-- The memory after the copy. -/
structure Copied (H : Heap (Data p)) (S : Word × Nat) (base m heap : Memory)
    (mine : List (Word × Nat)) (k : Nat) (sp kind data : Word) (cap : Nat)
    (code : List UInt8) : Prop where
  /-- The object. -/
  script : HeapScript heap (sp + 48#64) data cap code
  /-- The helper's storage. -/
  work : HeapWork H S base heap (scriptBlocks data cap ++ mine) k
  /-- The written slots. -/
  keeps : H.Keeps (spots sp copySpots) m heap
  /-- The signature version. -/
  kind : readLE heap (sp + 44#64) 4 = kind

/-- Every slot of the frame is part of the helper's stack. -/
theorem slots_part {os : List (Word × Nat)} (inside : Part (stackRange sp) S)
    (fit : ∀ o ∈ os, (o.1 + 65536#64).toNat + o.2 ≤ 65720) :
    ∀ q ∈ spots sp os, Part q S := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  refine Part.trans ?_ inside
  have := Part.at_ (s := stackRange sp) (o.1 + 65536#64) o.2 (fit o own)
  rwa [show (stackRange sp).1 + (o.1 + 65536#64) = sp + o.1 by
    change sp - 65536#64 + (o.1 + 65536#64) = sp + o.1
    rw [BitVec.add_comm o.1, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- The helper copies the script code into its own object. -/
theorem copyCode (cover : lib.Covers (heapLibrary H)) (linked : Linked p s.mem)
    (room : Room p sp) (inside : Part (stackRange sp) S)
    (work : HeapWork H S base s.mem mine (k + 1))
    (site : CallSite sp fs g (here + 352) s) (first : s.regs 2 = data)
    (last : s.regs 1 = data + word code.length) (small : code.length ≤ heapLimit)
    (read : UserSpan p.readable data code.length) (own : H.Owned s.mem data code.length)
    (gap : Apart S (data, code.length))
    (bytes : ShaReply.argument s.mem data (word code.length) = code)
    (next : ∀ t d cap, CallSite sp fs g (here + 504) t →
      Copied H S base s.mem t.mem mine k sp (((g 3).truncate 32).zeroExtend 64) d cap code →
      Served p lib post t) :
    Served p lib post s := by
  obtain ⟨pc, r, f, m, tls⟩ := s
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have limit : code.length < 2 ^ 31 := lt_of_le_of_lt small (by decide)
  rw [← kept 3 (by simp [calleeSaved])] at next
  have away : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 data code.length :=
    (gap.mono inside).reads
  by_cases short : code.length ≤ 28
  · have run := copyInline (f := f) (fs := tls) linked room top first last short read away
    obtain ⟨-, t, path, pc, fs, top', kept', keep, size, kind, copied⟩ := run
    refine .code path (next t (sp + 48#64) 0 ⟨pc, top', fun j mem => (kept' j mem).trans
      (kept j mem), fs, path.direction.trans df⟩ ⟨⟨.inl ⟨short, rfl, rfl, ?_⟩, copied.trans bytes⟩,
      ?_, .changes keep ?_, kind⟩)
    · rwa [BitVec.add_assoc]
    · rw [scriptBlocks_none]
      exact (work.changes keep fun q mem =>
        ⟨S, List.mem_cons_self, slots_part inside (by decide) q mem⟩).fewer
    · exact fun q mem => work.owned ⟨S, List.mem_cons_self, slots_part inside (by decide) q mem⟩
  · have long : 28 < code.length := not_le.mp short
    have slots (os : List (Word × Nat))
        (fit : ∀ o ∈ os, (o.1 + 65536#64).toNat + o.2 ≤ 65720) :
        ∀ q ∈ spots sp os, ∃ b ∈ S :: mine, Part q b := fun q mem =>
      ⟨S, List.mem_cons_self, slots_part inside fit q mem⟩
    obtain ⟨-, u, path, heap, call, len, keep, spill⟩ :=
      copyRequest (f := f) (fs := tls) linked room top first last long limit
    refine .code path ?_
    have value := Counts.value (n := code.length) (by omega)
    have link : u.mem = storeLE 8 heap (sp + 18446744073709551608#64) (here + 420) := by
      rw [← linkSlot_eq]; exact call.mem
    have kept1 : Changes (spots sp copySpots) m u.mem := by
      rw [link]
      exact StackReads.spot (StackBlock.spots_cover keep (by decide)) _ (by decide)
    have work1 := work.changes kept1 (slots _ (by decide))
    have linked1 := linked.changes kept1 (room.spots (by decide))
    have spill1 : Spilled u.mem sp data code.length (((r 3).truncate 32).zeroExtend 64) := by
      rw [link]
      constructor <;> x86_norm [spill.length, spill.first, spill.last, spill.kind]
    have slot1 (o : Word × Nat) (fit : ∀ q ∈ [o], (q.1 + 65536#64).toNat + q.2 ≤ 65720) :
        H.Owned u.mem (sp + o.1) o.2 :=
      work1.owned (r := (sp + o.1, o.2)) (slots [o] fit _ (by simp [spots]))
    have source : H.Owned u.mem data code.length ∧
        ShaReply.argument u.mem data (word code.length) = code := by
      have clear : Clear (spots sp copySpots) data code.length := fun q mem =>
        (gap.mono (slots_part inside (by decide) q mem)).reads
      exact ⟨(Heap.Keeps.changes kept1 fun q mem => work.owned (slots _ (by decide) q mem)).owned
        own clear, (kept1.argument (value.symm ▸ clear)).trans bytes⟩
    refine call.storage cover room (by decide) (path.direction.trans df) (by decide)
      ⟨by rw [len, value]; omega, by rw [len, value]; exact small.trans (by decide), k,
        by rw [len, value]; exact (work1.small small).room⟩ ?_
    rintro ⟨pc2, r2, f2, m2, tls2⟩ site2 grant
    simp only [HeapService.effect, len, value, call.scratch] at grant
    obtain ⟨rfl, top2, live2, rfl, df2⟩ := site2
    dsimp only at top2 live2 df2 grant
    have low : ∀ q ∈ [(sp + 18446744073709547512#64, 4096)], Part q S :=
      slots_part (os := [(18446744073709547512#64, 4096)]) inside (by decide)
    have work2 := (work1.small small).grant grant low (by omega)
    have linked2 := linked1.keeps grant.keeps
      (room.spots (os := [(18446744073709547512#64, 4096)]) (by decide))
    have mine2 := work2.usable _ List.mem_cons_self
    have write2 : UserSpan p.writable (r2 0) code.length :=
      ⟨mine2.1.1, fun i lt => ⟨(mine2.1.2 i lt).1, (mine2.1.2 i lt).2.2⟩⟩
    have old (o : Word × Nat) (fit : ∀ q ∈ [o], (q.1 + 65536#64).toNat + q.2 ≤ 65720)
        (clear : ∀ q ∈ [(18446744073709547512#64, 4096)], ∀ i : Fin o.2,
          q.2 ≤ (o.1 + BitVec.ofNat 64 i.val - q.1).toNat) :
        readLE m2 (sp + o.1) o.2 = readLE u.mem (sp + o.1) o.2 :=
      grant.keeps.read (slot1 o fit) (StackBlock.clearSpot sp o.1 o.2 clear)
    have spill2 : Spilled m2 sp data code.length (((r2 3).truncate 32).zeroExtend 64) := by
      rw [live2 3 (by simp [calleeSaved])]
      exact ⟨(old (8, 8) (by decide) (by decide)).trans spill1.length,
        (old (16, 8) (by decide) (by decide)).trans spill1.first,
        (old (24, 8) (by decide) (by decide)).trans spill1.last,
        (old (44, 4) (by decide) (by decide)).trans spill1.kind⟩
    have clear2 : Clear [(sp + 18446744073709547512#64, 4096)] data code.length := fun q mem =>
      (gap.mono (low q mem)).reads
    have apart2 : Apart (r2 0, code.length) (data, code.length) :=
      .of_reads (grant.apart source.1)
    obtain ⟨-, t, path, pc, fs, kept3, heap3, keep3, k44, k76, k48, k56, copied⟩ :=
      copyResume (f := f2) (fs := tls2) (a := r2 0) linked2 room top2 rfl spill2
        grant.nonzero long limit read write2 apart2.reads
    have work3 := work2.changes keep3 fun q mem =>
      ⟨S, List.mem_cons_self, slots_part inside (by decide) q mem⟩
    have work4 := work3.changes copied.changes fun q mem =>
      ⟨(r2 0, code.length), by simp, by obtain rfl := List.mem_singleton.mp mem; exact .refl⟩
    have after (o : Word × Nat) (fit : ∀ q ∈ [o], (q.1 + 65536#64).toNat + q.2 ≤ 65720) :
        readLE t.mem (sp + o.1) o.2 = readLE heap3 (sp + o.1) o.2 :=
      copied.changes.read (Clear.single ((work3.away _ List.mem_cons_self).symm.mono
        (slots_part inside fit (sp + o.1, o.2) (by simp [spots]))).symm.reads)
    have data3 : ShaReply.argument t.mem (r2 0) (word code.length) = code := by
      rw [copied.argument (by omega), keep3.argument (value.symm ▸ fun q mem =>
        (gap.mono (slots_part inside (by decide) q mem)).reads),
        grant.keeps.argument (value.symm ▸ source.1) (value.symm ▸ clear2)]
      exact source.2
    refine .code path (next t (r2 0) code.length ⟨pc, (kept3 4 (by simp)).trans top2,
      fun j mem => ((kept3 j (List.mem_cons_of_mem _ mem)).trans (live2 j mem)).trans
        (kept j mem), fs, path.direction.trans df2⟩ ⟨⟨.inr ⟨long, ?_, ?_, ?_, le_rfl, limit⟩,
        data3⟩, ?_, ?_, ?_⟩)
    · rw [BitVec.add_assoc]
      exact (after (76, 4) (by decide)).trans k76
    · exact (after (48, 8) (by decide)).trans k48
    · rw [BitVec.add_assoc]
      exact (after (56, 4) (by decide)).trans k56
    · rw [scriptBlocks_some long]
      exact work4
    · have own1 : ∀ q ∈ spots sp copySpots, H.Owned m q.1 q.2 := fun q mem =>
        work.owned (slots _ (by decide) q mem)
      have own2 : ∀ q ∈ spots sp [(8, 72)], H.Owned m2 q.1 q.2 := fun q mem =>
        work2.owned ⟨S, List.mem_cons_self, slots_part inside (by decide) q mem⟩
      have first : H.Keeps (spots sp copySpots) m heap3 :=
        ((Heap.Keeps.changes kept1 own1).trans (grant.keeps.parts (spots_parts
          (os := [(18446744073709547512#64, 4096)]) (by decide)))).trans
          ((Heap.Keeps.changes keep3 own2).parts (spots_parts (by decide)))
      refine first.drop ((Heap.Keeps.changes copied.changes fun q mem => ?_).mono (by simp))
        fun i lt => grant.since (fun own => (Heap.same kept1 own1).1 ▸ own) (hits_offset lt)
      obtain rfl := List.mem_singleton.mp mem
      exact work3.owned ⟨_, by simp, .refl⟩
    · exact ((after (44, 4) (by decide)).trans k44).trans (by rw [live2 3 (by simp [calleeSaved])])

end BtcLean.Impl.ISA.X86.CheckSig

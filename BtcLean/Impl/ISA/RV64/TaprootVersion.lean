import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.ObjectStore
import BtcLean.Impl.ISA.RV64.TaprootChoice
import BtcLean.Impl.ISA.RV64.TaprootReady
import BtcLean.Impl.ISA.TaprootPicks

/-!
  # The script path option of the btcd BIP341 signature hash on RV64

  verifyTapscript passes a closure that holds the leaf hash and the position of
  the last code separator. The closure stores them with key version zero.

  Checked claims:
  * The closure selects the BIP342 extension and keeps the annex.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth price : Nat} {I : Word → Prop}
  {start : Memory} {c ptr : Word} {ext : ScriptPathExtension}

/-- The closure stores the extension that it holds. -/
theorem version (deep : 8 ≤ depth)
    (code : Linked p I start (btcdRV64ScriptPathWithVersionBase, btcdRV64ScriptPathWithVersion))
    (align : c.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) c 40)
    (entry : readLE start c 8 = btcdRV64ScriptPathWithVersionBase)
    (ptrAt : readLE start (c + 8) 8 = ptr) (size : readLE start (c + 16) 8 = 32)
    (room : 32 ≤ (readLE start (c + 24) 8).toNat)
    (pos : readLE start (c + 32) 4 = ext.codeSeparatorPosition.toBitVec.zeroExtend 64)
    (leaf : Span (fun x => p.readable x ∧ I x) ptr 32)
    (bytes : ShaReply.argument start ptr 32 = ext.tapleafHash.bytes) (key : ext.keyVersion = 0)
    (quiet : Quiet p I start) :
    Choice p lib H depth price I start c fun x => (x.1, some ext) where
  closure := ⟨align, by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.1,
    by simpa [word] using (span.field 0 8 (by decide)).mono fun _ h => h.2⟩
  even := by rw [entry]; decide
  run a first os q x s pc s26 s10 even stack le high frame cached chosen live left := by
    rw [entry] at pc
    obtain ⟨sp, D, top⟩ := a
    dsimp only at stack le high
    have small := frame.enter (d := D) (top := 24) le_rfl high
    have base : GoLocals writerAssert p H ⟨sp, D, 24⟩ (s.regs 27) I start s.mem [] [] 0 s.mem :=
      ⟨small, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
    have low : GoLocals writerAssert p H ⟨sp - word 8, D - 8, 32⟩ (s.regs 27) I start s.mem
      [(0, 8)] [] 0 s.mem := base.deeper (k := 8) (by dsimp only; omega) rfl
    refine .block (from_pc pc ?_) fun t ht => .done ht
    have text := code.now frame
    have ex := code.1
    dsimp only at text ex
    have bound := frame.bound
    have guard := frame.guard
    dsimp only at bound
    rv_window text ex
    simp only [stack]
    rw [show readLE s.mem (s.regs 27 + 16) 8 = _ from frame.read guard.2.2]
    refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
    rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
    have at_ : sp + -8 = sp - word 8 := (BitVec.sub_eq_add_neg _ _).symm
    have zero : sp - word 8 + word 0 = sp - word 8 := BitVec.add_zero _
    -- The closure saves its link.
    have linkAt {pc : Word} {r : Nat → Word} {l : Fields} {m : Memory} {post : State → Prop}
        (h : GoLocals writerAssert p H ⟨sp - word 8, D - 8, 32⟩ (s.regs 27) I start s.mem
          [(0, 8)] l 0 m) (avoid : Avoid l [(0, 8)] 32)
        (run : ∀ q, GoLocals writerAssert p H ⟨sp - word 8, D - 8, 32⟩ (s.regs 27) I start s.mem
          [(0, 8)] ((0, 8, s.regs 1) :: l) 0 q → Text.Mapped btcdRV64ScriptPathWithVersionBase
            btcdRV64ScriptPathWithVersion q → CheckedArrives p ⟨pc, r, q⟩ post) :
        DataAccess p.writable (sp - word 8) 8 ∧
          CheckedArrives p ⟨pc, r, storeLE 8 m (sp - word 8) (s.regs 1)⟩ post := by
      have done := put (w := s.regs 1) h code 0 8 avoid (by decide) (by decide)
        (fun _ => Scan.read_eight _ _ _) run
      rwa [zero] at done
    rv_window text ex
    simp only [stack, at_]
    refine linkAt low (List.forall_mem_nil _) fun m0 low text => ?_
    rv_window text ex
    simp only [stack, at_]
    refine linkAt (low.forget (List.forall_mem_nil _)) (List.forall_mem_nil _)
      fun m1 low text => ?_
    rv_window text ex
    have f16 := field span align 16 8 (by decide) (.inr rfl) rfl
    have f24 := field span align 24 8 (by decide) (.inr rfl) rfl
    have f8 := field span align 8 8 (by decide) (.inr rfl) rfl
    have f32 := field span align 32 4 (by decide) (.inl rfl) rfl
    have r16 : readLE m1 (c + 16) 8 = 32 := (low.frame.read f16.2).trans size
    have r24 : readLE m1 (c + 24) 8 = _ := low.frame.read f24.2
    have r8 : readLE m1 (c + 8) 8 = ptr := (low.frame.read f8.2).trans ptrAt
    have r32 : readLE m1 (c + 32) 4 = _ := (low.frame.read f32.2).trans pos
    simp only [s26, s10, r16, r24, r8, r32]
    refine ⟨f16.1, f24.1, f8.1, f32.1, ?_⟩
    have done : GoLocals writerAssert p H ⟨sp, D, 24⟩ (s.regs 27) I start s.mem [] [] 0 m1 :=
      (low.forget (List.forall_mem_nil _)).higher (k := 8) (a := ⟨sp, D, 24⟩) (area := [])
        (l := []) small (by dsimp only; omega)
    have own := (chosen.fresh _ chosen.object).1
    have old (off : Nat) (fits : off + 8 ≤ 64) :
        readLE m1 (q + word off) 8 = readLE s.mem (q + word off) 8 :=
      done.effect.read (own.safe.field off 8 fits) (List.forall_mem_nil _)
    have fill : Filled q 64 m1 [(8, 8, readLE s.mem (q + word 8) 8),
        (16, 8, readLE s.mem (q + word 16) 8), (24, 8, readLE s.mem (q + word 24) 8)] m1 := by
      refine ⟨.refl, of_decide_eq_true rfl, fun f mem => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact old 8 (by decide)
      · exact old 16 (by decide)
      exact old 24 (by decide)
    refine fill.putBase (x := 1) own chosen.holds.aligned code.2.1 text 1 (by decide)
      (by simp [Avoid]) (by decide) (fun m => by simp [readLE, storeLE]) fun m2 fill text => ?_
    rv_window text ex
    simp only [s10]
    refine fill.put (x := 32) own chosen.holds.aligned code.2.1 text 40 8 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_
    rv_window text ex
    simp only [s10]
    refine fill.put (x := readLE start (c + 24) 8) own chosen.holds.aligned code.2.1 text 48 8
      (by decide) (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _)
      fun m4 fill text => ?_
    have off : readLE m4 btcdRV64Barrier 4 = 0 :=
      (fill.writes.read (own.spare (quiet.1.mono fun _ h => h.2))).trans
        ((low.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
    rv_window text ex
    rw [show btcdRV64ScriptPathWithVersionBase + 8152976#64 = btcdRV64Barrier by decide, off]
    refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
    rw [ite_eq_left (by decide)]
    rv_window text ex
    simp only [s10]
    refine fill.put (x := ptr) own chosen.holds.aligned code.2.1 text 32 8 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m5 fill text => ?_
    rv_window text ex
    simp only [s10]
    refine fill.put (x := 0) own chosen.holds.aligned code.2.1 text 56 1 (by decide)
      (by simp [Avoid]) (by decide) (fun _ => by simp [readLE, storeLE]) fun m6 fill text => ?_
    rv_window text ex
    simp only [s10]
    refine fill.put (x := ext.codeSeparatorPosition.toBitVec.zeroExtend 64) own
      chosen.holds.aligned code.2.1 text 60 4 (by decide) (by simp [Avoid]) (by decide)
      (fun _ => (slot_four _ _ _).trans (by bv_decide)) fun m7 fill text => ?_
    have clear : Clear [(q, 64)] (sp - word 8) 8 := by
      have lower := own.deeper (k := 8) frame (by dsimp only; omega)
      have gap := (lower.frame (off := 0) (l := 8) (frame.deeper (k := 8) (by dsimp only; omega)
        rfl) (by change 0 + 8 ≤ 8 + top; omega)).flip
      rw [show (StackArea.deeper ⟨sp, D, top⟩ 8).sp + word 0 = sp - word 8 from zero] at gap
      exact .single gap
    have back : readLE m7 (sp - word 8) 8 = s.regs 1 := by
      refine (fill.writes.read clear).trans ?_
      have known := low.holds _ (.head _)
      dsimp only at known
      rwa [zero] at known
    rv_window text ex
    simp only [back]
    have link := low.frame.get (o := word 0) (n := 8) (by change Slot 32 0 8; decide)
    dsimp only at link
    rw [zero] at link
    have wide {rs : List (Word × Nat)} {cost : Nat} {m heap : Memory}
        (e : GoEffect p writerAssert H sp rs cost m heap)
        (sub : ∀ r ∈ rs, r ∈ touched ⟨sp, D, top⟩ q 8) :
        GoEffect p writerAssert H sp (touched ⟨sp, D, top⟩ q 8) cost m heap :=
      e.mono fun r mem => ⟨r, sub r mem, .refl r⟩
    have e1 := wide done.effect (List.forall_mem_nil _)
    have e2 : GoEffect p writerAssert H sp (touched ⟨sp, D, top⟩ q 8) 0 m1 m7 :=
      (own.after done.effect.grown).own (.head _) fill.writes
    have e := e1.trans e2
    have get (f : Nat × Nat × Word) (mem : f ∈ _) := fill.holds f mem
    refine ⟨link, ⟨even, ?_, rfl⟩, os, chosen.version (ext := ext) (ptr := ptr) frame e high ?_ ?_
      (get (32, 8, ptr) (by field_mem)) (get (40, 8, 32) (by field_mem)) ?_ leaf ?_ ?_
      (get (60, 4, _) (by field_mem)), ?_⟩
    · exact (BitVec.sub_add_cancel _ _).trans stack.symm
    · have byte := get (0, 1, 1) (by field_mem)
      dsimp only at byte
      rw [show q + word 0 = q from BitVec.add_zero _] at byte
      exact byte_of_read (b := 1) byte
    · intro off mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact get (8, 8, _) (by field_mem)
      · exact get (16, 8, _) (by field_mem)
      exact get (24, 8, _) (by field_mem)
    · rw [show readLE m7 (q + 48) 8 = _ from get (48, 8, _) (by field_mem)]
      exact room
    · exact (frame.argument (len := 32) (leaf.mono fun _ h => h.2)).trans bytes
    · rw [key]
      exact byte_of_read (b := 0) (get (56, 1, 0) (by field_mem))
    refine (e.mono fun r mem => ⟨r, ?_, .refl r⟩).weaken (Nat.zero_le _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_append_left _ chosen.object
    exact List.mem_append_right _ mem

end BtcLean.Impl.ISA.RV64.Taproot

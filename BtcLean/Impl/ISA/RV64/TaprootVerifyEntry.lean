import BtcLean.Impl.ISA.RV64.TaprootAnnexOption
import BtcLean.Impl.ISA.RV64.TaprootEntry
import BtcLean.Impl.ISA.TaprootVerifier

/-!
  # The Verify method of the btcd Taproot verifier on RV64 up to its hash

  The method builds the option for the annex, if there is one, and calls the
  signature hash. The closure lies on the heap and the slice of options lies in
  the frame of the method.

  Checked claims:
  * The method passes the fields of its record and exactly one option for an
    annex.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The address of the Verify method. -/
abbrev method : Word := btcdRV64TaprootSigVerifierVerifyBase

/-- The parts of the stack that the method may change. -/
def methodArea : List (Nat × Nat) := [(0, 248), (256, 8)]

/-- The words that the method saves at its entry. -/
abbrev kept (link c : Word) : Fields := [(256, 8, c), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g c link o ptr len cap : Word}
  {D depth cost : Nat} {I : Word → Prop} {start : Memory} {s : State} {v : Args} {l : Fields}
  {key sig : List UInt8} {annex : Option (List UInt8)}

/-- The state of the method at one program counter. -/
abbrev InMethod := ReadyIn 264 methodArea

/-- The prologue saves the record and tests the annex. -/
theorem methodEnter (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify))
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start start [(8, 8)] [] 0 s.mem)
    (deep : 368 ≤ D) (pc : s.pc = method) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = c)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H (S - word 248) g (D - 248) I start start
        (if readLE start (c + 112) 8 = 0 then method + 44 else method + 54) (kept link c) 0 u ∧
        u.regs 5 = readLE start (c + 112) 8 ∧ u.regs 10 = c := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 248, D - 248, 264⟩ g I start start methodArea []
      0 s.mem := h.deeper (k := 248) (by dsimp only; omega) rfl
  have base : S + -248 = S - word 248 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -120).toNat = S.toNat - 120 := by
    rw [show S + -120 = S - word 120 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  have linkAt {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 248, D - 248, 264⟩ g I start start methodArea [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 248, D - 248, 264⟩ g I start start methodArea
        [(0, 8, w)] 0 q → Text.Mapped method btcdRV64TaprootSigVerifierVerify q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 248) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 248) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 248 + word 0 = S - word 248 from BitVec.add_zero _] at done
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt seat fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkAt (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
  rv_window text ex
  simp only [arg]
  refine put seat code 256 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have f := field record.span record.aligned 112 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [arg]
  rw [show readLE m2 (c + 112) 8 = _ from seat.frame.read f.2]
  refine ⟨f.1, _, .refl, ⟨?_, rfl, thread, seat⟩, rfl, arg⟩
  dsimp only
  by_cases none : readLE start (c + 112) 8 = 0
  · simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  simp

/-- The hash type in the low half of its register. -/
private theorem low_type (v : Args) : (typeWord v).truncate 32 = v.hashType.toBitVec := by
  simp [typeWord]

/-- The method can load the arguments of the signature hash. -/
private theorem loads {m : Memory} {a : StackArea} (f : GoFrame p H a g I start m)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    (DataAccess p.readable (c + 88) 8 ∧ DataAccess p.readable (c + 72) 4 ∧
      DataAccess p.readable (c + 96) 8 ∧ DataAccess p.readable (c + 104) 8 ∧
      DataAccess p.readable (c + 136) 8 ∧ DataAccess p.readable (c + 144) 8 ∧
      DataAccess p.readable (c + 152) 8) ∧
    readLE m (c + 88) 8 = v.hashes ∧ readLE m (c + 72) 4 = typeWord v ∧
      readLE m (c + 96) 8 = v.tx ∧ readLE m (c + 104) 8 = v.index ∧
      readLE m (c + 136) 8 = v.prevs ∧ readLE m (c + 144) 8 = v.count := by
  have part (off k : Nat) (fits : off + k ≤ 160) (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :=
    field record.span record.aligned off k fits even at_
  have read (off k : Nat) (fits : off + k ≤ 160) (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :
      readLE m (c + word off) k = readLE start (c + word off) k :=
    f.read (part off k fits even at_).2
  exact ⟨⟨(part 88 8 (by decide) (.inr rfl) rfl).1, (part 72 4 (by decide) (.inl rfl) rfl).1,
    (part 96 8 (by decide) (.inr rfl) rfl).1, (part 104 8 (by decide) (.inr rfl) rfl).1,
    (part 136 8 (by decide) (.inr rfl) rfl).1, (part 144 8 (by decide) (.inr rfl) rfl).1,
    (part 152 8 (by decide) (.inr rfl) rfl).1⟩,
    (read 88 8 (by decide) (.inr rfl) rfl).trans record.hashes,
    (read 72 4 (by decide) (.inl rfl) rfl).trans record.type,
    (read 96 8 (by decide) (.inr rfl) rfl).trans record.tx,
    (read 104 8 (by decide) (.inr rfl) rfl).trans record.index,
    (read 136 8 (by decide) (.inr rfl) rfl).trans record.prevs,
    (read 144 8 (by decide) (.inr rfl) rfl).trans record.count⟩

/-- Without an annex the method passes no option. -/
theorem methodPlain (h : InMethod p H sp g depth I start start (method + 44) (kept link c) cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify)) (arg : s.regs 10 = c)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start here (kept link c) cost u ∧
        u.regs 1 = method + 200 ∧ Passes v 0 0 u.regs := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, r1, r2, r3, r4, r5, r6⟩ := loads h.locals.frame record
  rv_window text ex
  rv_window text ex
  simp only [arg, r1, r2, r3, r4, r5, r6]
  exact ⟨a1, a2, a3, a4, a5, a6, a7, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide,
    rfl, low_type v, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The words that the method keeps during the allocation of the closure. -/
abbrev asking (link c ptr len cap : Word) : Fields :=
  (88, 8, cap) :: (96, 8, len) :: (104, 8, ptr) :: kept link c

/-- With an annex the method asks for a closure. -/
theorem methodAsk (h : InMethod p H sp g depth I start start (method + 54) (kept link c) cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify)) (arg : s.regs 10 = c)
    (at_ : s.regs 5 = readLE start (c + 112) 8)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start btcdRV64NewObjectTrampolineBase
        (asking link c (readLE start (c + 112) 8) (readLE start (c + 120) 8)
          (readLE start (c + 128) 8)) cost u ∧
        u.regs 1 = method + 80 ∧ u.regs 10 = GoType.annex.base := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have f1 := field record.span record.aligned 120 8 (by decide) (.inr rfl) rfl
  have f2 := field record.span record.aligned 128 8 (by decide) (.inr rfl) rfl
  rv_window text ex
  simp only [h.stack, at_]
  refine put h.locals code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m0 (c + 120) 8 = _ from seat.frame.read f1.2]
  refine ⟨f1.1, put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m1 (c + 128) 8 = _ from seat.frame.read f2.2]
  refine ⟨f2.1, put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- A store to the frame that also keeps the fields of an object. -/
private theorem putBeside {pc w : Word} {r : Nat → Word} {m heap : Memory} {fs : Fields}
    {n : Nat} {post : State → Prop}
    (h : GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea l cost m)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I o n heap) (live : H.Grown 0 heap m)
    (fields : Holds m o fs) (within : ∀ f ∈ fs, f.1 + f.2.1 ≤ n)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify)) (off : Nat)
    (avoid : Avoid l [(off, 8)] 264) (fits : Within [(off, 8)] methodArea)
    (slot : Slot 264 (word off) 8)
    (run : ∀ q, GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start start methodArea
      ((off, 8, w) :: l) cost q → H.Grown 0 heap q → Holds q o fs →
      Text.Mapped method btcdRV64TaprootSigVerifierVerify q → CheckedArrives p ⟨pc, r, q⟩ post)
    (inner : off + 8 ≤ 264 := by decide) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) w⟩ post := by
  have next := h.save (w := w) off 8 avoid fits inner (Scan.read_eight _ _ _)
  have step := h.stored (w := w) off 8 inner
  refine ⟨h.frame.grant slot, run _ next (live.trans step.grown) (fun f mem => ?_)
    (code.now next.frame)⟩
  exact (step.read (((own.after live).safe).field f.1 f.2.1 (within f mem))
    (((own.after live).parts (rs := [(off, 8)]) h.frame (by simpa using inner)).field f.1 f.2.1
      (within f mem))).trans (fields f mem)

/-- The fields of the closure that holds an annex. -/
abbrev closure (ptr len cap : Word) : Fields :=
  [(8, 8, ptr), (24, 8, cap), (16, 8, len), (0, 8, btcdRV64KeyPathWithAnnexBase)]

/-- The method fills the closure and the slice of options. -/
theorem methodFill
    (h : InMethod p H sp g depth I start start (method + 80) (asking link c ptr len cap) cost s)
    (code : Linked p I start (method, btcdRV64TaprootSigVerifierVerify)) (arg : s.regs 10 = o)
    (own : GoLocals.Fresh p H ⟨sp, depth, 264⟩ I start s.mem [(o, 32)]) (align : o.toNat % 8 = 0)
    (quiet : Quiet p I start)
    (record : VerifierAt (fun x => p.readable x ∧ I x) start c v key sig annex) :
    CheckedArrives p s fun u =>
      InMethod p H sp g depth I start start here ((112, 8, o) :: kept link c) cost u ∧
        u.regs 1 = method + 200 ∧ Passes v (sp + 112) 1 u.regs ∧
        Holds u.mem o (closure ptr len cap) ∧ H.Grown 0 s.mem u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have mine := (own _ (.head _)).1
  have fill : Filled o 32 s.mem [] s.mem :=
    ⟨.refl, List.forall_mem_nil _, List.forall_mem_nil _⟩
  have cell (f : Nat × Nat × Word) (mem : f ∈ asking link c ptr len cap) (inner : f.1 + f.2.1 ≤ 264)
      {m : Memory} {fs : Fields} (fill : Filled o 32 s.mem fs m) :
      readLE m (sp + word f.1) f.2.1 = f.2.2 :=
    (fill.writes.read (.single (mine.frame h.locals.frame inner).flip)).trans (h.know f mem)
  rv_window text ex
  simp only [arg]
  refine fill.putBase (x := btcdRV64KeyPathWithAnnexBase) mine align code.2.1 text 8 (by decide)
    (List.forall_mem_nil _) (by decide) (fun q => (Scan.read_eight _ _ _).trans
      (by change _ + _ = _; decide)) fun m0 fill text => ?_
  rv_window text ex
  simp only [h.stack, arg, show readLE m0 (sp + 96) 8 = len from
    cell (96, 8, len) (by field_mem) (by change 104 ≤ 264; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := len) mine align code.2.1 text 16 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 fill text => ?_⟩
  rv_window text ex
  simp only [h.stack, arg, show readLE m1 (sp + 88) 8 = cap from
    cell (88, 8, cap) (by field_mem) (by change 96 ≤ 264; decide) fill]
  refine ⟨h.get (by decide), fill.put (x := cap) mine align code.2.1 text 24 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 fill text => ?_⟩
  have off : readLE m2 btcdRV64Barrier 4 = 0 :=
    (fill.writes.read (mine.spare (quiet.1.mono fun _ h => h.2))).trans
      ((h.locals.frame.read (quiet.1.mono fun _ h => h.2)).trans quiet.2)
  rv_window text ex
  rw [show method + (8155240#64 + -568) = btcdRV64Barrier by decide, off]
  refine ⟨⟨by decide, quiet.1.mono fun _ h => h.1⟩, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, show readLE m2 (sp + 104) 8 = ptr from
    cell (104, 8, ptr) (by field_mem) (by change 112 ≤ 264; decide) fill]
  refine ⟨h.get (by decide), ?_⟩
  rv_window text ex
  simp only [arg]
  refine fill.put (x := ptr) mine align code.2.1 text 8 8 (by decide)
    (by simp [Avoid]) (by decide) (fun _ => Scan.read_eight _ _ _) fun m3 fill text => ?_
  have seat := h.locals.object own fill.writes
  have live : H.Grown 0 s.mem m3 :=
    (mine.own (C := writerAssert) (rs := [(o, 32)]) (.head _) fill.writes).grown
  have seat := seat.forget (l' := kept link c) fun f mem => .tail _ (.tail _ (.tail _ mem))
  have holds := fill.holds
  have within := fill.inside
  rv_window text ex
  simp only [h.stack]
  refine putBeside seat mine live holds within code 112 (of_decide_eq_true rfl)
    (by decide) (by decide) fun m4 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    120 (of_decide_eq_true rfl) (by decide) (by decide) fun m5 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    128 (of_decide_eq_true rfl) (by decide) (by decide) fun m6 seat live holds text => ?_
  rv_window text ex
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    136 (of_decide_eq_true rfl) (by decide) (by decide) fun m7 seat live holds text => ?_
  rv_window text ex
  simp only [h.stack, arg]
  refine putBeside (seat.forget fun _ => .tail _) mine live holds within code
    112
    (of_decide_eq_true rfl) (by decide) (by decide) fun m8 seat live holds text => ?_
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, r1, r2, r3, r4, r5, r6⟩ := loads seat.frame record
  rv_window text ex
  simp only [h.stack, show readLE m8 (sp + 256) 8 = c from
    seat.holds (256, 8, c) (by field_mem), r1, r2, r3, r4, r5, r6]
  exact ⟨h.get (by decide), a1, a2, a3, a4, a5, a6, a7, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide,
    ⟨rfl, low_type v, rfl, rfl, rfl, rfl, rfl, rfl⟩, holds, live⟩

end BtcLean.Impl.ISA.RV64.Taproot

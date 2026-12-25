import BtcLean.Impl.ISA.RV64.CanonicalPushRuntime
import BtcLean.Impl.ISA.RV64.FinalDataAccess

/-!
# btcd's canonicalDataPushScript returns the push of its data on RV64

Checked claims:

* `returns_push`: for data of 2 to 75 bytes, btcd's `canonicalDataPushScript` calls the
  runtime three times. Then it returns a new array and a nil error. The array holds the
  length and the data. The protected bytes outside the frame keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.CanonicalPush

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject kept_before)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.RV64.FinalData (textAway)

set_option maxRecDepth 32768

variable {p : Permissions} {Q : Word → Prop} {b g src ra a v up : Word} {m heap out : Memory}
  {n k : Nat} {respond : State → Option State} {s : State} {bytes : List UInt8}

/-- The words in the frame that the function reads after its calls, and the word at the
stack pointer of its caller. -/
def Slots (m : Memory) (b ra up src : Word) (n : Nat) : Prop :=
  readLE m b 8 = ra ∧ readLE m (b + 72) 8 = up ∧ readLE m (b + 80) 8 = src ∧
  readLE m (b + 88) 8 = word n

/-- A range of the frame of the function is protected. -/
private theorem framed_span (fits : b.toNat + 104 ≤ 2 ^ 64) (off k : Nat) (lo : 72 ≤ off)
    (hi : off + k ≤ 104) : Span (framed Q b) (b + word off) k := by
  refine ⟨?_, fun i lt => .inr ⟨off - 72 + i, by omega, ?_⟩⟩
  · rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [word, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [← BitVec.ofNat_add, show (72 : Word) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add]
  congr 1
  omega

/-- The runtime keeps these words. -/
private theorem Slots.keeps (h : Slots m b ra up src n) (fits : b.toNat + 104 ≤ 2 ^ 64)
    (keep : Keeps (framed Q b) m heap) : Slots heap b ra up src n :=
  ⟨(keep.read ⟨by omega, fun i lt => .inl (.inr ⟨i, lt, rfl⟩)⟩).trans h.1,
    (keep.read (framed_span fits 72 8 (by decide) (by decide))).trans h.2.1,
    (keep.read (framed_span fits 80 8 (by decide) (by decide))).trans h.2.2.1,
    (keep.read (framed_span fits 88 8 (by decide) (by decide))).trans h.2.2.2⟩

/-- A write to other bytes keeps these words. -/
private theorem Slots.clear (h : Slots m b ra up src n) (keep : Framed m heap a k)
    (away : DisjointRead a k b 104) : Slots heap b ra up src n :=
  ⟨(keep _ _ (by simpa using away.field 0 8 (by decide))).trans h.1,
    (keep _ _ (away.field 72 8 (by decide))).trans h.2.1,
    (keep _ _ (away.field 80 8 (by decide))).trans h.2.2.1,
    (keep _ _ (away.field 88 8 (by decide))).trans h.2.2.2⟩

/-- A store between the link and the caller's part of the frame keeps these words. -/
private theorem Slots.store {off : Word} (h : Slots m b ra up src n)
    (low : 8 ≤ off.toNat ∧ off.toNat + 8 ≤ 72) :
    Slots (storeLE 8 m (b + off) v) b ra up src n := by
  have keep {d : Word} (hi : d.toNat + 8 ≤ 8 ∨ 72 ≤ d.toNat ∧ d.toNat + 8 ≤ 104) :
      readLE (storeLE 8 m (b + off) v) (b + d) 8 = readLE m (b + d) 8 := by
    refine DisjointRead.read_field _ _ _ _ _ _ _ ?_
    intro i
    have := i.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have zero : readLE (storeLE 8 m (b + off) v) b 8 = readLE m b 8 := by
    simpa using keep (d := 0) (by decide)
  exact ⟨zero.trans h.1, (keep (by decide)).trans h.2.1,
    (keep (by decide)).trans h.2.2.1, (keep (by decide)).trans h.2.2.2⟩

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- For data of 2 to 75 bytes, `canonicalDataPushScript` returns a new array and a nil
error. The array holds the length and the data. -/
theorem returns_push (pc : s.pc = btcdRV64CanonicalDataPushBase) (stack : s.regs 2 = b + 72)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (start : s.regs 10 = src) (size : s.regs 11 = word bytes.length) (thread : s.regs 27 = g)
    (few : 2 ≤ bytes.length ∧ bytes.length ≤ 75) (program : Program p Q b s.mem)
    (read : Span p.readable b 104) (write : Span p.writable b 104) (aligned : b.toNat % 8 = 0)
    (guard : DataAccess p.readable (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (b + 72).toNat)
    (script : Span p.readable src bytes.length) (given : Span Q src bytes.length)
    (outside : DisjointRead b 104 src bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (src + word i) = bytes[i].toBitVec)
    (runtime : Runtime p Q respond b g src bytes.length s) :
    ∃ t, Via p respond b g src bytes.length s t ∧ t.pc = s.regs 1 ∧ t.regs 2 = b + 72 ∧
      t.regs 27 = g ∧ t.regs 11 = word (bytes.length + 1) ∧ t.regs 13 = 0 ∧
      Room p (framed Q b) b (t.regs 10) (bytes.length + 1) ∧
      (∀ i (hi : i < (UInt8.ofNat bytes.length :: bytes).length),
        t.mem (t.regs 10 + word i) = (UInt8.ofNat bytes.length :: bytes)[i].toBitVec) ∧
      Preserved Q b 104 s.mem t.mem ∧ readLE t.mem (b + 72) 8 = readLE s.mem (b + 72) 8 := by
  have fits : b.toNat + 104 ≤ 2 ^ 64 := write.1
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack even start size thread program room contents ⊢
  subst pc
  -- the first request
  obtain ⟨⟨_, r₁, _⟩, run₁, rfl, link₁, top₁, g₁, type₁, rfl⟩ :=
    askByte program.body.1 program.body.2.1 program.toObject.1 program.toObject.2.1
      program.body.2.2.2 program.toObject.2.2.2 write aligned stack (by rw [thread]; exact guard)
      (by rw [thread, stack]; exact room) (by
        rw [size, word, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (_ + 18446744073709551614) % _ < 74
        omega)
  dsimp only at link₁ top₁ g₁ type₁
  have whole : Framed m (asked m b r) b 104 :=
    Framed.write (off := 88) (v := r 11) (width := 8) (by decide)
      (Framed.write (off := 80) (v := r 10) (width := 8) (by decide)
        (Framed.write (off := 0) (v := r 1) (width := 8) (by decide)
          (Framed.write (off := 0) (v := r 1) (width := 8) (by decide)
            (fun _ _ _ => rfl : Framed m m b 104))))
  have pres₁ : Preserved Q b 104 m (asked m b r) := of_framed whole
  have slots₁ : Slots (asked m b r) b (r 1) (readLE m (b + 72) 8) src bytes.length := by
    have zero {x : Memory} : readLE x b 8 = readLE x (b + 0) 8 := by rw [addZero]
    simp (disch := decide) only [asked, Slots, zero, DisjointRead.read_field, start, size]
    exact ⟨Scan.read_eight .., trivial, Scan.read_eight .., Scan.read_eight ..⟩
  have now := program.after pres₁
  have call₁ : ByteCall p b g ⟨btcdRV64NewObjectBase, r₁, asked m b r⟩ :=
    ⟨⟨rfl, link₁, top₁, g₁.trans thread, now.object.1, now.object.2.1⟩, type₁, now.single.1,
      now.single.2.1⟩
  obtain ⟨⟨_, r₁', m₁⟩, reply₁, ⟨pc₁, rsp₁, tg₁, keep₁⟩, room₁, runtime⟩ := runtime _ run₁ call₁
  dsimp only at pc₁ rsp₁ tg₁ keep₁ room₁
  rw [link₁] at pc₁
  rw [top₁] at rsp₁
  subst pc₁
  replace pres₁ := pres₁.respond (kept_before (kept_before keep₁))
  replace slots₁ := slots₁.keeps fits keep₁
  replace now := program.after pres₁
  -- the second request
  obtain ⟨⟨_, r₂, _⟩, run₂, rfl, link₂, top₂, g₂, old₂, len₂, one₂, num₂, type₂, rfl⟩ :=
    askGrow now.body.1 now.body.2.1 now.toGrow.1 now.toGrow.2.1 read aligned rsp₁ slots₁.2.2.2
      room₁.2.1 (textAway room₁.2.1 now.body.2.1.2) (textAway room₁.2.1 now.toGrow.2.1.2)
  dsimp only at link₂ top₂ g₂ old₂ len₂ one₂ num₂ type₂
  have byte : Framed m₁ (storeLE 1 m₁ (r₁' 10) (word bytes.length)) (r₁' 10) 1 := by
    have : Framed m₁ (storeLE 1 m₁ (r₁' 10 + 0) (word bytes.length)) (r₁' 10) 1 :=
      Framed.write (by decide) fun _ _ _ => rfl
    rwa [addZero] at this
  have grown (a : Word) (n : Nat) (safe : Span Q a n) : Span (framed Q b) a n :=
    safe.mono fun _ h => .inl (.inl h)
  have pres₂ : Preserved Q b 104 m (storeLE 1 m₁ (r₁' 10) (word bytes.length)) :=
    pres₁.trans fun a n safe _ => byte a n (room₁.apart (grown a n safe))
  have slots₂ := slots₁.clear byte room₁.2.2.flip
  have held : storeLE 1 m₁ (r₁' 10) (word bytes.length) (r₁' 10) =
      (UInt8.ofNat bytes.length).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [storeLE, word]
  replace now := program.after pres₂
  have call₂ : GrowCall p b g bytes.length ⟨btcdRV64GrowSliceBase, r₂,
      storeLE 1 m₁ (r₁' 10) (word bytes.length)⟩ :=
    ⟨⟨rfl, link₂, top₂, g₂.trans (tg₁.trans (g₁.trans thread)), now.grow.1, now.grow.2.1⟩,
      len₂.trans (by rw [word, word, BitVec.ofNat_add]; rfl), one₂, num₂, type₂, now.byte.1,
      now.byte.2.1, by dsimp only; rw [old₂]; exact room₁.1.2.1, write.field 8 40 (by decide)⟩
  obtain ⟨⟨_, r₂', m₂⟩, reply₂, ⟨⟨pc₂, rsp₂, tg₂, keep₂⟩, count₂, room₂, first⟩, runtime⟩ :=
    runtime _ run₂ call₂
  dsimp only at pc₂ rsp₂ tg₂ keep₂ count₂ room₂ first
  rw [link₂] at pc₂
  rw [top₂] at rsp₂
  rw [old₂, held] at first
  subst pc₂
  replace pres₂ := pres₂.respond (kept_before (kept_before keep₂))
  replace slots₂ := slots₂.keeps fits keep₂
  replace now := program.after pres₂
  -- the third request
  obtain ⟨⟨_, r₃, _⟩, run₃, rfl, link₃, top₃, g₃, dst₃, src₃, num₃, rfl⟩ :=
    askCopy now.body.1 now.body.2.1 now.toMove.1 now.toMove.2.1 now.body.2.2.2 now.toMove.2.2.2
      read write aligned rsp₂ slots₂.2.2.1 slots₂.2.2.2
  dsimp only at link₃ top₃ g₃ dst₃ src₃ num₃
  have lower {x : Memory} {off w : Word} (fits : off.toNat + 8 ≤ 104) :
      Framed x (storeLE 8 x (b + off) w) b 104 := Framed.write fits fun _ _ _ => rfl
  generalize eq : storeLE 8 (storeLE 8 (storeLE 8 m₂ (b + 64) (r₂' 10)) (b + 48) (r₂' 11))
    (b + 56) (r₂' 12) = m₃ at run₃ runtime
  have within : Framed m₂ m₃ b 104 := by
    rw [← eq]
    exact fun a n away => (lower (by decide) a n away).trans
      ((lower (by decide) a n away).trans (lower (by decide) a n away))
  have pres₃ : Preserved Q b 104 m m₃ := pres₂.trans (of_framed within)
  have slots₃ : Slots m₃ b (r 1) (readLE m (b + 72) 8) src bytes.length := by
    rw [← eq]
    exact ((slots₂.store (by decide)).store (by decide)).store (by decide)
  have saved : readLE m₃ (b + 64) 8 = r₂' 10 ∧ readLE m₃ (b + 48) 8 = r₂' 11 ∧
      readLE m₃ (b + 56) 8 = r₂' 12 := by
    rw [← eq]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]
  replace now := program.after pres₃
  have target := room₂.2.1.field 1 bytes.length (by omega)
  have call₃ : CopyCall p b g src bytes.length ⟨btcdRV64MemmoveBase, r₃, m₃⟩ :=
    ⟨⟨rfl, link₃, top₃, g₃.trans (tg₂.trans (g₂.trans (tg₁.trans (g₁.trans thread)))),
      now.move.1, now.move.2.1⟩, src₃, num₃, script, by dsimp only; rw [dst₃]; exact target⟩
  obtain ⟨⟨_, r₃', m₄⟩, reply₃, ⟨pc₃, rsp₃, tg₃, -⟩, moved⟩ := runtime _ run₃ call₃
  dsimp only at pc₃ rsp₃ tg₃ moved
  rw [link₃] at pc₃
  rw [top₃] at rsp₃
  rw [dst₃] at moved
  subst pc₃
  have gap := (room₂.2.2.flip.storeField 1 bytes.length (by omega))
  have copied : Framed m₃ m₄ (r₂' 10 + 1) bytes.length := by
    have := LegacyBuffer.move_frame m₃ (r₂' 10 + 1) src (word bytes.length)
    rwa [← moved, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have pres₄ : Preserved Q b 104 m m₄ := pres₃.trans fun a n safe _ =>
    copied a n ((room₂.apart (grown a n safe)).storeField 1 bytes.length (by omega))
  replace slots₃ := slots₃.clear copied gap
  replace now := program.after pres₄
  -- the return
  obtain ⟨last, t, run₄, dec, step, pc', rsp, tg, x10, x11, -, x13, mem⟩ :=
    leave now.body.1 now.body.2.1 read aligned rsp₃
      ((copied _ _ (gap.field 64 8 (by decide))).trans saved.1)
      ((copied _ _ (gap.field 48 8 (by decide))).trans saved.2.1)
      ((copied _ _ (gap.field 56 8 (by decide))).trans saved.2.2) slots₃.1 even
  have start₃ : m₃ (r₂' 10) = (UInt8.ofNat bytes.length).toBitVec := by
    have := within.byte room₂.2.2 (i := 0) (by omega)
    rw [show r₂' 10 + word 0 = r₂' 10 from addZero _] at this
    exact this.trans first
  refine ⟨t, ⟨_, _, _, _, _, _, run₁, call₁, reply₁, run₂, call₂, reply₂, run₃, call₃, reply₃,
    run₄.tail step⟩, pc', rsp, tg.trans (tg₃.trans call₃.1.2.2.2.1), x11.trans count₂, x13,
    by rw [x10]; exact room₂, ?_, by rw [mem]; exact pres₄, by rw [mem]; exact slots₃.2.1⟩
  intro i hi
  rw [mem, x10, moved]
  refine LegacyBuffer.move_append (pre := [UInt8.ofNat bytes.length]) (bytes := bytes)
    (dst := r₂' 10) ?_ ?_ ?_ ?_ i hi
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact (congrArg m₃ (addZero _)).trans start₃
  · exact fun k hk => (pres₃.byte given outside hk).trans (contents k hk)
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [List.length_singleton]
    omega

end BtcLean.Impl.ISA.RV64.CanonicalPush

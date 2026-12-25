import BtcLean.Impl.ISA.X86.CanonicalPushRuntime
import BtcLean.Impl.ISA.X86.FinalDataAccess

/-!
  # btcd's canonicalDataPushScript returns the push of its data on x86-64

  Checked claims:
  * For data of 2 to 75 bytes, the function calls the runtime three times.
  * It then returns a new array and a nil error.
  * The array holds the length and the data.
  * The protected bytes outside the frame keep their values.
-/

namespace BtcLean.Impl.ISA.X86.CanonicalPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.Heap (Preserved of_framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject kept_before)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.X86.FinalData (textAway)

set_option maxRecDepth 32768

variable {p : Permissions} {Q : Word → Prop} {b g fs src ra bp a v : Word} {m heap out : Memory}
  {n k : Nat} {respond : State → Option State} {s : State} {bytes : List UInt8}

/-- The words in the frame that the function reads after its calls. -/
def Slots (m : Memory) (b bp ra src : Word) (n : Nat) : Prop :=
  readLE m (b + 72#64) 8 = bp ∧ readLE m (b + 80#64) 8 = ra ∧ readLE m (b + 88#64) 8 = src ∧
  readLE m (b + 96#64) 8 = word n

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
private theorem Slots.keeps (h : Slots m b bp ra src n) (fits : b.toNat + 104 ≤ 2 ^ 64)
    (keep : Keeps (framed Q b) m heap) : Slots heap b bp ra src n :=
  ⟨(keep.read (framed_span fits 72 8 (by decide) (by decide))).trans h.1,
    (keep.read (framed_span fits 80 8 (by decide) (by decide))).trans h.2.1,
    (keep.read (framed_span fits 88 8 (by decide) (by decide))).trans h.2.2.1,
    (keep.read (framed_span fits 96 8 (by decide) (by decide))).trans h.2.2.2⟩

/-- A write to other bytes keeps these words. -/
private theorem Slots.clear (h : Slots m b bp ra src n) (keep : Framed m heap a k)
    (away : DisjointRead a k b 104) : Slots heap b bp ra src n :=
  ⟨(keep _ _ (away.field 72 8 (by decide))).trans h.1,
    (keep _ _ (away.field 80 8 (by decide))).trans h.2.1,
    (keep _ _ (away.field 88 8 (by decide))).trans h.2.2.1,
    (keep _ _ (away.field 96 8 (by decide))).trans h.2.2.2⟩

/-- A store in the lower part of the frame keeps these words. -/
private theorem Slots.store {off : Word} (h : Slots m b bp ra src n) (low : off.toNat + 8 ≤ 72) :
    Slots (storeLE 8 m (b + off) v) b bp ra src n := by
  have keep {d : Word} (hi : 72 ≤ d.toNat ∧ d.toNat + 8 ≤ 104) :
      readLE (storeLE 8 m (b + off) v) (b + d) 8 = readLE m (b + d) 8 := by
    refine DisjointRead.read_field _ _ _ _ _ _ _ ?_
    intro i
    have := i.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨(keep (by decide)).trans h.1, (keep (by decide)).trans h.2.1,
    (keep (by decide)).trans h.2.2.1, (keep (by decide)).trans h.2.2.2⟩

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- For data of 2 to 75 bytes, canonicalDataPushScript returns a new array and a nil
error. The array holds the length and the data. -/
theorem returns_push (pc : s.pc = btcdAMD64CanonicalDataPushBase) (stack : s.regs 4 = b + 80)
    (link : readLE s.mem (b + 80) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (start : s.regs 0 = src) (size : s.regs 3 = word bytes.length) (thread : s.regs 14 = g)
    (seg : s.fsBase = fs) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (few : 2 ≤ bytes.length ∧ bytes.length ≤ 75) (program : Program p Q b s.mem)
    (read : UserSpan p.readable b 104) (write : UserSpan p.writable b 104)
    (guard : UserSpan p.readable (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (b + 80).toNat)
    (script : UserSpan p.readable src bytes.length) (given : Span Q src bytes.length)
    (outside : DisjointRead b 104 src bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (src + word i) = bytes[i].toBitVec)
    (runtime : Runtime p Q respond b g fs src bytes.length s) :
    ∃ t, Via p respond b g fs src bytes.length s t ∧ t.pc = ra ∧ t.regs 4 = b + 88 ∧
      t.regs 5 = s.regs 5 ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 3 = word (bytes.length + 1) ∧ t.regs 7 = 0 ∧
      Room p (framed Q b) b (t.regs 0) (bytes.length + 1) ∧
      (∀ i (hi : i < (UInt8.ofNat bytes.length :: bytes).length),
        t.mem (t.regs 0 + word i) = (UInt8.ofNat bytes.length :: bytes)[i].toBitVec) ∧
      Preserved Q b 104 s.mem t.mem := by
  have fits : b.toNat + 104 ≤ 2 ^ 64 := write.1
  obtain ⟨_, r, f, m, tls⟩ := s
  dsimp only at pc stack link start size thread seg lo hi program room contents ⊢
  subst pc
  obtain rfl : tls = fs := seg
  -- the first request
  obtain ⟨_, ⟨_, r₁, f₁, _, tls⟩, run₁, rfl, top₁, bp₁, g₁, rfl, lo₁, hi₁, type₁, rfl⟩ :=
    askByte (f := f) (fs := tls) program.body.1 program.body.2.1 (textAway write program.body.2.1)
      write stack (by rw [thread]; exact guard) (by rw [thread]; exact room) (by
        rw [size, word, BitVec.toNat_add, BitVec.toNat_ofNat]
        change (_ + 18446744073709551614) % _ < 74
        omega)
  dsimp only at top₁ bp₁ g₁ lo₁ hi₁ type₁
  have whole : Framed m (asked m b r) b 104 := by
    have := Framed.write (off := 0) (v := btcdAMD64CanonicalDataPushBase + 115) (width := 8)
      (by decide) (Framed.write (off := 96) (v := r 3) (width := 8) (by decide)
        (Framed.write (off := 88) (v := r 0) (width := 8) (by decide)
          (Framed.write (off := 72) (v := r 5) (width := 8) (by decide)
            (fun _ _ _ => rfl : Framed m m b 104))))
    rwa [addZero] at this
  have pres₁ : Preserved Q b 104 m (asked m b r) := of_framed whole
  have slots₁ : Slots (asked m b r) b (r 5) ra src bytes.length := by
    have zero {x : Memory} : storeLE 8 x b (btcdAMD64CanonicalDataPushBase + 115) =
        storeLE 8 x (b + 0) (btcdAMD64CanonicalDataPushBase + 115) := by rw [addZero]
    simp (disch := decide) only [asked, Slots, zero, DisjointRead.read_field, start, size]
    exact ⟨Scan.read_eight .., link, Scan.read_eight .., Scan.read_eight ..⟩
  have here (x : Memory) (w : Word) : readLE (storeLE 8 x b w) b 8 = w := Scan.read_eight ..
  have low : UserSpan p.readable b 8 := by simpa using read.field 0 8 (by decide)
  have now := program.after pres₁
  have call₁ : ByteCall p b g tls ⟨btcdAMD64NewObjectBase, r₁, f₁, asked m b r, tls⟩ :=
    ⟨⟨rfl, top₁, g₁.trans thread, rfl, lo₁.trans lo, hi₁.trans hi, low, here _ _, now.object.1,
      now.object.2.1⟩, type₁, now.single.1, now.single.2.1⟩
  obtain ⟨⟨_, r₁', f₁', m₁, tls₁⟩, reply₁, ⟨pc₁, rsp₁, rbp₁, tg₁, seg₁, l₁, h₁, keep₁⟩, room₁,
    runtime⟩ := runtime _ run₁ call₁
  dsimp only at pc₁ rsp₁ rbp₁ tg₁ seg₁ l₁ h₁ keep₁ room₁
  rw [top₁] at pc₁ rsp₁
  replace pc₁ := pc₁.trans (here _ _)
  subst pc₁ seg₁
  replace pres₁ := pres₁.respond (kept_before keep₁)
  replace slots₁ := slots₁.keeps fits keep₁
  replace now := program.after pres₁
  -- the second request
  obtain ⟨_, ⟨_, r₂, f₂, _, tls₁⟩, run₂, rfl, top₂, bp₂, g₂, rfl, lo₂, hi₂, old₂, len₂, one₂,
      num₂, type₂, rfl⟩ :=
    askGrow (f := f₁') (fs := tls₁) now.body.1 now.body.2.1 read write rsp₁ slots₁.2.2.2 room₁.2.1
      (textAway room₁.2.1 now.body.2.1)
  dsimp only at top₂ bp₂ g₂ lo₂ hi₂ old₂ len₂ one₂ num₂ type₂
  have obj {x : Memory} : storeLE 1 x (r₁' 0) (word bytes.length) =
      storeLE 1 x (r₁' 0 + 0) (word bytes.length) := by rw [addZero]
  have bottom {x : Memory} {w : Word} : storeLE 8 x b w = storeLE 8 x (b + 0) w := by rw [addZero]
  have byte : Framed m₁ (storeLE 1 m₁ (r₁' 0) (word bytes.length)) (r₁' 0) 1 := by
    rw [obj]
    exact Framed.write (by decide) fun _ _ _ => rfl
  have cell {x : Memory} {w : Word} : Framed x (storeLE 8 x b w) b 104 := by
    rw [bottom]
    exact Framed.write (by decide) fun _ _ _ => rfl
  have grown (a : Word) (n : Nat) (safe : Span Q a n) : Span (framed Q b) a n :=
    safe.mono fun _ => .inl
  have pres₂ : Preserved Q b 104 m (storeLE 8 (storeLE 1 m₁ (r₁' 0) (word bytes.length)) b
      (btcdAMD64CanonicalDataPushBase + 149)) := (pres₁.trans fun a n safe _ =>
    byte a n (room₁.apart (grown a n safe))).trans (of_framed cell)
  have slots₂ : Slots (storeLE 8 (storeLE 1 m₁ (r₁' 0) (word bytes.length)) b
      (btcdAMD64CanonicalDataPushBase + 149)) b (r 5) ra src bytes.length := by
    rw [bottom]
    exact (slots₁.clear byte room₁.2.2.flip).store (by decide)
  have held : storeLE 8 (storeLE 1 m₁ (r₁' 0) (word bytes.length)) b
      (btcdAMD64CanonicalDataPushBase + 149) (r₁' 0) = (UInt8.ofNat bytes.length).toBitVec := by
    have := cell (x := storeLE 1 m₁ (r₁' 0) (word bytes.length))
      (w := btcdAMD64CanonicalDataPushBase + 149) |>.byte room₁.2.2 (i := 0) (by decide)
    rw [show r₁' 0 + word 0 = r₁' 0 from addZero _] at this
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp [storeLE, word]
  replace now := program.after pres₂
  have call₂ : GrowCall p b g tls₁ bytes.length ⟨btcdAMD64GrowSliceBase, r₂, f₂,
      storeLE 8 (storeLE 1 m₁ (r₁' 0) (word bytes.length)) b
        (btcdAMD64CanonicalDataPushBase + 149), tls₁⟩ :=
    ⟨⟨rfl, top₂, g₂.trans (tg₁.trans (g₁.trans thread)), rfl,
      lo₂.trans (l₁.trans (lo₁.trans lo)), hi₂.trans (h₁.trans (hi₁.trans hi)), low, here _ _,
      now.grow.1, now.grow.2.1⟩, len₂.trans (by rw [word, word, BitVec.ofNat_add]; rfl), one₂,
      num₂, type₂, now.byte.1, now.byte.2.1, by dsimp only; rw [old₂]; exact room₁.1.2.1,
      write.field 8 40 (by decide)⟩
  obtain ⟨⟨_, r₂', f₂', m₂, tls₂⟩, reply₂, ⟨⟨pc₂, rsp₂, rbp₂, tg₂, seg₂, l₂, h₂, keep₂⟩, count₂,
    room₂, first⟩, runtime⟩ := runtime _ run₂ call₂
  dsimp only at pc₂ rsp₂ rbp₂ tg₂ seg₂ l₂ h₂ keep₂ count₂ room₂ first
  rw [top₂] at pc₂ rsp₂
  replace pc₂ := pc₂.trans (here _ _)
  rw [old₂, held] at first
  subst pc₂ seg₂
  replace pres₂ := pres₂.respond (kept_before keep₂)
  replace slots₂ := slots₂.keeps fits keep₂
  replace now := program.after pres₂
  -- the third request
  obtain ⟨_, ⟨_, r₃, f₃, _, tls₂⟩, run₃, rfl, top₃, bp₃, g₃, rfl, lo₃, hi₃, dst₃, src₃, num₃,
      rfl⟩ :=
    askCopy (f := f₂') (fs := tls₂) now.body.1 now.body.2.1 (textAway write now.body.2.1) read write
      rsp₂ slots₂.2.2.1 slots₂.2.2.2
  dsimp only at top₃ bp₃ g₃ lo₃ hi₃ dst₃ src₃ num₃
  have lower {x : Memory} {off w : Word} (fits : off.toNat + 8 ≤ 104) :
      Framed x (storeLE 8 x (b + off) w) b 104 := Framed.write fits fun _ _ _ => rfl
  generalize eq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m₂ (b + 64) (r₂' 0)) (b + 48) (r₂' 3))
    (b + 56) (r₂' 1)) b (btcdAMD64CanonicalDataPushBase + 182) = m₃ at run₃ runtime
  have within : Framed m₂ m₃ b 104 := by
    rw [← eq]
    exact fun a n away => (cell a n away).trans ((lower (by decide) a n away).trans
      ((lower (by decide) a n away).trans (lower (by decide) a n away)))
  have pres₃ : Preserved Q b 104 m m₃ := pres₂.trans (of_framed within)
  have slots₃ : Slots m₃ b (r 5) ra src bytes.length := by
    rw [← eq, bottom]
    exact (((slots₂.store (by decide)).store (by decide)).store (by decide)).store (by decide)
  have saved : readLE m₃ (b + 64#64) 8 = r₂' 0 ∧ readLE m₃ (b + 48#64) 8 = r₂' 3 ∧
      readLE m₃ (b + 56#64) 8 = r₂' 1 := by
    rw [← eq, bottom]
    simp (disch := decide) only [DisjointRead.read_field]
    exact ⟨Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..⟩
  have back : readLE m₃ b 8 = btcdAMD64CanonicalDataPushBase + 182 := by
    rw [← eq]
    exact here _ _
  replace now := program.after pres₃
  have target := room₂.2.1.field 1 bytes.length (by omega)
  have call₃ : CopyCall p b g tls₂ src bytes.length ⟨btcdAMD64MemmoveBase, r₃, f₃, m₃, tls₂⟩ :=
    ⟨⟨rfl, top₃, g₃.trans (tg₂.trans (g₂.trans (tg₁.trans (g₁.trans thread)))), rfl,
      lo₃.trans (l₂.trans (lo₂.trans (l₁.trans (lo₁.trans lo)))),
      hi₃.trans (h₂.trans (hi₂.trans (h₁.trans (hi₁.trans hi)))), low, back, now.move.1,
      now.move.2.1⟩, src₃, num₃, script, by dsimp only; rw [dst₃]; exact target⟩
  obtain ⟨⟨_, r₃', f₃', m₄, tls₃⟩, reply₃, ⟨pc₃, rsp₃, rbp₃, tg₃, seg₃, l₃, h₃, -⟩, moved⟩ :=
    runtime _ run₃ call₃
  dsimp only at pc₃ rsp₃ rbp₃ tg₃ seg₃ l₃ h₃ moved
  rw [top₃] at pc₃ rsp₃
  replace pc₃ := pc₃.trans back
  rw [dst₃] at moved
  subst pc₃ seg₃
  have gap := (room₂.2.2.flip.storeField 1 bytes.length (by omega))
  have copied : Framed m₃ m₄ (r₂' 0 + 1) bytes.length := by
    have := LegacyBuffer.move_frame m₃ (r₂' 0 + 1) src (word bytes.length)
    rwa [← moved, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have pres₄ : Preserved Q b 104 m m₄ := pres₃.trans fun a n safe _ =>
    copied a n ((room₂.apart (grown a n safe)).storeField 1 bytes.length (by omega))
  replace slots₃ := slots₃.clear copied gap
  replace now := program.after pres₄
  -- the return
  obtain ⟨last, t, run₄, dec, step, pc', rsp, rbp, tg, seg, l, h, x0, x3, -, x7, mem⟩ :=
    leave (f := f₃') (fs := tls₃) now.body.1 now.body.2.1 read rsp₃
      ((copied _ _ (gap.field 64 8 (by decide))).trans saved.1)
      ((copied _ _ (gap.field 48 8 (by decide))).trans saved.2.1)
      ((copied _ _ (gap.field 56 8 (by decide))).trans saved.2.2) slots₃.1 slots₃.2.1 canonical
  have start₃ : m₃ (r₂' 0) = (UInt8.ofNat bytes.length).toBitVec := by
    have := within.byte room₂.2.2 (i := 0) (by omega)
    rw [show r₂' 0 + word 0 = r₂' 0 from addZero _] at this
    exact this.trans first
  refine ⟨t, ⟨_, _, _, _, _, _, run₁, call₁, reply₁, run₂, call₂, reply₂, run₃, call₃, reply₃,
    run₄.tail step⟩, pc', rsp, rbp, tg.trans (tg₃.trans call₃.1.2.2.1), seg,
    l.trans (l₃.trans call₃.1.2.2.2.2.1), h.trans (h₃.trans call₃.1.2.2.2.2.2.1),
    x3.trans count₂, x7, by rw [x0]; exact room₂, ?_, by rw [mem]; exact pres₄⟩
  intro i hi
  rw [mem, x0, moved]
  refine LegacyBuffer.move_append (pre := [UInt8.ofNat bytes.length]) (bytes := bytes)
    (dst := r₂' 0) ?_ ?_ ?_ ?_ i hi
  · intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact (congrArg m₃ (addZero _)).trans start₃
  · exact fun k hk => (pres₃.byte given outside hk).trans (contents k hk)
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [List.length_singleton]
    omega

end BtcLean.Impl.ISA.X86.CanonicalPush

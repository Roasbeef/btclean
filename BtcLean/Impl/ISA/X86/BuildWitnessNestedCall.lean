import BtcLean.Impl.ISA.X86.BuildWitnessNested
import BtcLean.Impl.ISA.X86.BuildWitnessNestedCode
import BtcLean.Impl.ISA.X86.ProgramFound

/-!
  # btcd's buildWitnessProgram asks for the push of a nested program on x86-64

  Checked claims:
  * If the input script is one direct push of a witness program, then the last push
    starts at its second byte.
  * The helper finds the witness program in the redeem script and calls
    canonicalDataPushScript on it.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {sp vm ptr cap ra bp g fs w q len c : Word}
  {sig program : List UInt8} {ver : Nat} {s : State} {t : Script.Token}

/-- If the input script is one direct push of a witness program, then the slice of the
last push starts at its second byte. -/
theorem slice_place (slice : FinalData.Slice ptr sig t q len c)
    (found : Script.witnessProgram? t.data = some (ver, program))
    (single : sig = UInt8.ofNat t.data.length :: t.data) : q = ptr + 1 := by
  obtain ⟨op, size, eq, low, high, count, -⟩ := Program.parts found
  obtain ⟨k, start, inside, bytes⟩ := slice.2.2.2 (by rw [eq]; exact List.cons_ne_nil _ _)
  have total : sig.length = t.data.length + 1 := by rw [single]; simp
  have one : k = 1 := by
    by_contra other
    obtain rfl : k = 0 := by omega
    have first (i : Nat) (lt : i < t.data.length) : t.data[i] = sig[i]'(by omega) := by
      rw [List.getElem_of_eq bytes, List.getElem_take, List.getElem_drop]
      simp
    have zero := first 0 (by omega)
    have next := first 1 (by omega)
    simp only [single, List.getElem_cons_zero, List.getElem_cons_succ] at zero next
    rw [zero] at next
    have here : t.data[1] = size := by simp [eq]
    have := congrArg UInt8.toNat (here.symm.trans next)
    rw [UInt8.toNat_ofNat'] at this
    omega
  rw [start, one]
  rfl

/-- The words that the helper keeps for the redeem script at `q`. -/
def Redeem (m : Memory) (sp q len c : Word) : Prop :=
  readLE m (frame sp + 56#64) 8 = q ∧ readLE m (frame sp + 40#64) 8 = len ∧
  readLE m (frame sp + 48#64) 8 = c

/-- They are in the upper part of the frame. -/
theorem Redeem.high (h : Redeem m sp q len c) (same : High sp m heap) : Redeem heap sp q len c :=
  ⟨(same _ _ (by decide) (by decide)).trans h.1, (same _ _ (by decide) (by decide)).trans h.2.1,
    (same _ _ (by decide) (by decide)).trans h.2.2⟩

/-- If the last push is a witness program, the helper calls canonicalDataPushScript on
it. -/
theorem At.asks (h : At 293 m sp vm ptr cap bp ra g fs sig s w)
    (slice : FinalData.Slice ptr sig t (s.regs 0) (s.regs 3) (s.regs 1))
    (found : Script.witnessProgram? t.data = some (ver, program))
    (single : sig = UInt8.ofNat t.data.length :: t.data)
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161) :
    CheckedArrives p s (fun u => u.pc = btcdAMD64CanonicalDataPushBase ∧ u.regs 4 = frame sp ∧
      u.regs 14 = g ∧ u.fsBase = fs ∧ u.regs 46 = 0 ∧ u.regs 47 = 0 ∧ u.regs 0 = ptr + 1 ∧
      u.regs 3 = word t.data.length ∧
      readLE u.mem (frame sp) 8 = btcdAMD64BuildWitnessProgramBase + 372 ∧
      Framed m u.mem (lowest sp) 457 ∧ Kept u.mem sp vm ptr (word sig.length) cap bp ra w ∧
      Redeem u.mem sp (ptr + 1) (word t.data.length) (s.regs 1)) := by
  have place := slice_place slice found single
  have few := Program.size found
  have total : sig.length = t.data.length + 1 := by rw [single]; simp
  obtain ⟨pc, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := h
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top thread seg lo hi framed kept slice place ⊢
  obtain ⟨size, -⟩ := slice
  subst pc
  obtain rfl : tls = fs := seg
  have now := code.after access.write (low_framed framed)
  have full : r 3 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change t.data.length = 0 at this
    omega
  obtain ⟨_, ⟨_, r₁, f₁, _, tls⟩, one, rfl, top₁, g₁, rfl, l₁, h₁, x0, x3, rfl⟩ :=
    testData (f := f) (fs := tls) now.build now.method write top full
  dsimp only at top₁ g₁ l₁ h₁ x0 x3
  have zero (a : Word) : a + 0 = a := BitVec.add_zero a
  have bottom {x : Memory} {v : Word} : Framed x (storeLE 8 x (frame sp) v) (lowest sp) 384 := by
    have := slot_framed (m := x) (sp := sp) (off := 0) (n := 8) (v := v) (by decide)
    rwa [zero] at this
  have bottom' {x : Memory} {v : Word} : High sp x (storeLE 8 x (frame sp) v) := by
    have := High.store (sp := sp) (m := x) (off := 0) (v := v) (by decide)
    rwa [zero] at this
  have held : Framed heap (heldData heap (frame sp) (r 0) (r 3) (r 1)) (lowest sp) 384 :=
    fun a n away => (slot_framed (by decide) a n away).trans
      ((slot_framed (by decide) a n away).trans (slot_framed (by decide) a n away))
  have step₁ := fun a n away => (bottom (v := btcdAMD64BuildWitnessProgramBase + 327) a n
    away).trans (held a n away)
  have pushed := fun a n away => (step₁ a n away).trans (framed a n away)
  have kept₁ := kept.after step₁
  have redeem : Redeem (heldData heap (frame sp) (r 0) (r 3) (r 1)) sp (ptr + 1)
      (word t.data.length) (r 1) := by
    rw [← place, ← size]
    simp (disch := decide) only [Redeem, heldData, DisjointRead.read_field]
    exact ⟨Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..⟩
  have redeem₁ := redeem.high (bottom' (v := btcdAMD64BuildWitnessProgramBase + 327))
  have env := access.after (low_framed pushed)
  have now₁ := code.after access.write (low_framed pushed)
  have link₀ : readLE (storeLE 8 (heldData heap (frame sp) (r 0) (r 3) (r 1)) (frame sp)
      (btcdAMD64BuildWitnessProgramBase + 327)) (frame sp) 8 =
      btcdAMD64BuildWitnessProgramBase + 327 := Scan.read_eight ..
  have cell : DisjointRead (frame sp + 8) 8 (r 0) t.data.length := by
    have := (access.tables.1.storeField 304 8 (by decide)).field 1 t.data.length (by omega)
    rwa [show lowest sp + BitVec.ofNat 64 304 = frame sp + 8 by
      rw [← (lowest_at sp).2.1, BitVec.add_assoc]; rfl, show ptr + BitVec.ofNat 64 1 = r 0 from
        place.symm] at this
  obtain ⟨_, ⟨_, r₂, f₂, _, tls⟩, two, _, step, pc', rsp, -, g₂, fs₂, l₂, h₂, yes, rfl⟩ :=
    Program.isProgram (r := r₁) (f := f₁) (fs := tls) (bytes := t.data) (data := r 0) now₁.check
      now₁.test ((textAway write now₁.test).storeField 8 8 (by decide))
      (write.field 8 8 (by decide))
      top₁ (by simpa using read.field 0 8 (by decide)) (by rw [link₀]; decide) x0 (x3.trans size)
      (by rw [place]; exact access.script.field 1 _ (by omega)) cell
      (by
        intro i hi
        have at_ := env.contents (1 + i) (by omega)
        have same : t.data[i] = sig[1 + i] := by
          simp only [single, Nat.add_comm 1 i, List.getElem_cons_succ]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [place, BitVec.add_assoc, word, word, BitVec.ofNat_add]
        rfl) found
  dsimp only at pc' rsp g₂ fs₂ l₂ h₂ yes
  rw [link₀] at pc'
  subst pc' fs₂
  have next : Framed heap (storeLE 8 (storeLE 8 (heldData heap (frame sp) (r 0) (r 3) (r 1))
      (frame sp) (btcdAMD64BuildWitnessProgramBase + 327)) (frame sp + 8) (r 0)) (lowest sp) 384 :=
    fun a n away => (slot_framed (by decide) a n away).trans (step₁ a n away)
  have stored := fun a n away => (next a n away).trans (framed a n away)
  have now₂ := code.after access.write (low_framed stored)
  have redeem₂ := redeem₁.high (High.store (sp := sp) (off := 8) (v := r 0) (by decide))
  obtain ⟨_, ⟨_, r₃, f₃, _, tls⟩, three, rfl, top₃, -, g₃, rfl, l₃, h₃, y0, y3, -, rfl⟩ :=
    callCanonical (f := f₂) (fs := tls) now₂.build now₂.method read write rsp yes redeem₂.1
      redeem₂.2.1 redeem₂.2.2
  dsimp only at top₃ g₃ l₃ h₃ y0 y3
  exact ⟨by dsimp only; decide, _, (one.trans (two.tail step)).trans three, rfl, top₃,
    g₃.trans (g₂.trans (g₁.trans thread)), rfl, l₃.trans (l₂.trans (l₁.trans lo)),
    h₃.trans (h₂.trans (h₁.trans hi)), y0, y3, Scan.read_eight ..,
    low_framed fun a n away => (bottom a n away).trans (stored a n away),
    (kept.after next).after bottom, redeem₂.high bottom'⟩

end BtcLean.Impl.ISA.X86.BuildWitness

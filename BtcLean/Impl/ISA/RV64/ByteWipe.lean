import BtcLean.Impl.ISA.RV64.ByteLoop

/-!
  # A zero loop of the Go compiler in other registers

  newTxSigHashes clears an array of 32 bytes with the zero loop of the
  compiler. The loop has its address in register 11 and its end in register 5.

  Checked claims:
  * The loop stores four zero words.
-/

namespace BtcLean.Impl.ISA.RV64.ByteLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Segwit (byteAt spill8)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The loop that sets 32 bytes from register 11 to zero. -/
def zerosHigh : Array (BitVec 8) := #[
    0x23#8, 0x80#8, 0x05#8, 0x00#8, 0xa3#8, 0x80#8, 0x05#8, 0x00#8, 0x23#8, 0x81#8, 0x05#8,
    0x00#8, 0xa3#8, 0x81#8, 0x05#8, 0x00#8, 0x23#8, 0x82#8, 0x05#8, 0x00#8, 0xa3#8, 0x82#8,
    0x05#8, 0x00#8, 0x23#8, 0x83#8, 0x05#8, 0x00#8, 0xa3#8, 0x83#8, 0x05#8, 0x00#8, 0xa1#8,
    0x05#8, 0xe3#8, 0x9f#8, 0xb2#8, 0xfc#8]

variable {p : Permissions} {b d v w pc : Word} {r : Nat → Word} {m : Memory} {k : Nat}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- One more byte of a word reaches memory. -/
private theorem grow (small : k < 8) (same : v.truncate 8 = (w >>> (8 * k)).truncate 8) :
    storeLE 1 (storeLE k m d w) (d + word k) v = storeLE (k + 1) m d w := by
  funext x
  unfold storeLE
  have place : (x - (d + word k)).toNat < 1 ↔ (x - d).toNat = k := by
    rw [← BitVec.sub_sub, word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (x - d).isLt
    omega
  by_cases here : (x - d).toNat = k
  · rw [ite_eq_left (place.mpr here), ite_eq_left (by omega), here,
      show (x - (d + word k)).toNat = 0 by have := place.mpr here; omega]
    simpa using same
  rw [ite_eq_right (mt place.mp here)]
  by_cases low : (x - d).toNat < k
  · rw [ite_eq_left low, ite_eq_left (by omega)]
  rw [ite_eq_right low, ite_eq_right (by omega)]

/-- The branch at the end of a round goes back unless the round was the last. -/
private theorem side {c : Prop} [Decidable c] {x y low high back : Word}
    (same : c ↔ x = y) (loop : low + back = 0) :
    (if (y != x) = true then b + (low + back) else b + high) =
      if c then b + high else b := by
  by_cases eq : x = y
  · rw [ite_eq_left (same.mpr eq), ite_eq_right (by simp [eq])]
  rw [ite_eq_right (mt same.mp eq), ite_eq_left (by simpa using Ne.symm eq), loop]
  exact BitVec.add_zero b

private theorem more (a : Word) (i : Nat) (small : i < 4) :
    a + word (8 * i) + 8 = a + word (8 * (i + 1)) := by
  rw [BitVec.add_assoc]
  interval_cases i <;> rfl

private theorem last (a : Word) (i : Nat) (small : i < 4) :
    a + word (8 * (i + 1)) = a + 32 ↔ i = 3 := by
  constructor
  · intro h
    have same : (a + word (8 * (i + 1)) - a).toNat = (a + 32 - a).toNat := by rw [h]
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel, word,
      BitVec.toNat_ofNat] at same
    change _ = 32 at same
    omega
  rintro rfl
  rfl

/-- The round clears the byte at offset `k`. -/
private theorem clear (ex : TextAccess p b code.size) (write : Span p.writable d 8)
    (text : Mapped b code (storeLE k m d 0))
    (run : Mapped b code (storeLE (k + 1) m d 0) →
      CheckedArrives p ⟨pc, r, storeLE (k + 1) m d 0⟩ post)
    (small : k < 8 := by decide) :
    DataAccess p.writable (d + word k) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 (storeLE k m d 0) (d + word k) 0⟩ post := by
  have access : DataAccess p.writable (d + word k) 1 :=
    ⟨Nat.mod_one _, write.field k 1 (by omega)⟩
  refine ⟨access, (putCode (pc := pc) (r := r) (post := post) text ex access (v := 0)
    fun text => ?_).2⟩
  rw [grow small (by simp)] at text ⊢
  exact run text

/-- One round of the zero loop. -/
private theorem wipe (ex : TextAccess p b zerosHigh.size) (text : Mapped b zerosHigh m)
    (write : Span p.writable (r 11) 8) :
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = (if r 11 + 8 = r 5 then b + 38 else b) ∧ u.regs 11 = r 11 + 8 ∧
        (∀ k, k ≠ 11 → u.regs k = r k) ∧ u.mem = storeLE 8 m (r 11) 0 := by
  refine from_pc (BitVec.add_zero b).symm ?_
  dsimp only
  rv_window text ex
  have first := clear (k := 0) (r := r) (pc := b + 4#64) (m := m) (post := fun u =>
      u.pc = (if r 11 + 8 = r 5 then b + 38 else b) ∧ u.regs 11 = r 11 + 8 ∧
        (∀ k, k ≠ 11 → u.regs k = r k) ∧ u.mem = storeLE 8 m (r 11) 0) ex write text fun text => ?_
  · rwa [show r 11 + word 0 = r 11 from BitVec.add_zero _] at first
  rv_window text ex
  refine clear (k := 1) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 2) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 3) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 4) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 5) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 6) ex write text fun text => ?_
  rv_window text ex
  refine clear (k := 7) ex write text fun text => ?_
  rv_window text ex
  exact ⟨_, .refl, side Iff.rfl (by decide), rfl, fun k a => by simp [put_apply, a], rfl⟩

/-- The zero loop stores four zero words. -/
theorem zeroHigh (ex : TextAccess p b zerosHigh.size) (text : Mapped b zerosHigh m)
    (stop : r 5 = r 11 + 32) (write : Span p.writable (r 11) 32) :
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = b + 38 ∧ (∀ k, k ≠ 11 → u.regs k = r k) ∧ u.mem = store4 m (r 11) fun _ => 0 := by
  have turn (i : Nat) (small : i < 4) (r' : Nat → Word) (q : Memory) (text : Mapped b zerosHigh q)
      (rx : r' 11 = r 11 + word (8 * i)) (stop : r' 5 = r 11 + 32) :
      CheckedArrives p ⟨b, r', q⟩ fun u => u.pc = (if i = 3 then b + 38 else b) ∧
        u.regs 11 = r 11 + word (8 * (i + 1)) ∧ (∀ k, k ≠ 11 → u.regs k = r' k) ∧
        Mapped b zerosHigh u.mem ∧ u.mem = storeLE 8 q (r 11 + word (8 * i)) 0 := by
    have w : Span p.writable (r 11 + word (8 * i)) 8 := write.field _ 8 (by omega)
    obtain ⟨u, run, upc, u5, keep, um⟩ := wipe (r := r') ex text (by rw [rx]; exact w)
    rw [rx] at um
    refine ⟨u, run, ?_, by rw [u5, rx, more _ _ small], keep, ?_, um⟩
    · rw [upc, rx, stop, more _ _ small]
      exact if_congr (last _ _ small) rfl rfl
    rw [um]
    exact text.afterStore 8 _ (codeAway w ex.2)
  have nil (a : Word) : a = a + word (8 * 0) := (BitVec.add_zero a).symm
  obtain ⟨⟨p1, r1, m1⟩, t1, h1, x1, k1, c1, e1⟩ := turn 0 (by decide) r m text (nil _) stop
  dsimp only at h1 x1 k1 c1 e1
  obtain rfl : p1 = b := h1
  obtain ⟨⟨p2, r2, m2⟩, t2, h2, x2, k2, c2, e2⟩ := turn 1 (by decide) r1 m1 c1 x1
    ((k1 5 (by decide)).trans stop)
  dsimp only at h2 x2 k2 c2 e2
  obtain rfl : p2 = p1 := h2
  obtain ⟨⟨p3, r3, m3⟩, t3, h3, x3, k3, c3, e3⟩ := turn 2 (by decide) r2 m2 c2 x2
    ((k2 5 (by decide)).trans ((k1 5 (by decide)).trans stop))
  dsimp only at h3 x3 k3 c3 e3
  obtain rfl : p3 = p2 := h3
  obtain ⟨u, t4, h4, x4, k4, c4, e4⟩ := turn 3 (by decide) r3 m3 c3 x3
    ((k3 5 (by decide)).trans ((k2 5 (by decide)).trans ((k1 5 (by decide)).trans stop)))
  refine ⟨u, t1.trans (t2.trans (t3.trans t4)), h4, fun k a =>
    (k4 k a).trans ((k3 k a).trans ((k2 k a).trans (k1 k a))), ?_⟩
  rw [e4, e3, e2, e1, store4, ← nil (r 11)]
  rfl

end BtcLean.Impl.ISA.RV64.ByteLoop

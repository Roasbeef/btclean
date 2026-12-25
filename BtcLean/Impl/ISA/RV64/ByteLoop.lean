import BtcLean.Impl.ISA.RV64.SegwitStores
import BtcLean.Impl.ISA.RV64.TaprootReady

/-!
  # The byte loops of the Go compiler on RV64

  The compiler copies an array of 32 bytes with a loop of four rounds. Each
  round copies eight bytes one at a time. A second loop sets 32 bytes to
  zero. The functions of the Taproot script path contain the same three copy
  loops and the same zero loop, which differ only in their registers.

  Checked claims:
  * A copy loop stores the four words of the source.
  * The zero loop stores four zero words.
-/

namespace BtcLean.Impl.ISA.RV64.ByteLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Segwit (byteAt spill8)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The loop with its source in register 7 and its destination in register 10. -/
def fromLow : Array (BitVec 8) := #[
    0x83#8, 0x82#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x55#8, 0x00#8, 0x83#8, 0x82#8, 0x13#8,
    0x00#8, 0xa3#8, 0x00#8, 0x55#8, 0x00#8, 0x83#8, 0x82#8, 0x23#8, 0x00#8, 0x23#8, 0x01#8,
    0x55#8, 0x00#8, 0x83#8, 0x82#8, 0x33#8, 0x00#8, 0xa3#8, 0x01#8, 0x55#8, 0x00#8, 0x83#8,
    0x82#8, 0x43#8, 0x00#8, 0x23#8, 0x02#8, 0x55#8, 0x00#8, 0x83#8, 0x82#8, 0x53#8, 0x00#8,
    0xa3#8, 0x02#8, 0x55#8, 0x00#8, 0x83#8, 0x82#8, 0x63#8, 0x00#8, 0x23#8, 0x03#8, 0x55#8,
    0x00#8, 0x83#8, 0x82#8, 0x73#8, 0x00#8, 0xa3#8, 0x03#8, 0x55#8, 0x00#8, 0xa1#8, 0x03#8,
    0x21#8, 0x05#8, 0xe3#8, 0x1e#8, 0x73#8, 0xfa#8]

/-- The loop with its source in register 10 and its destination in register 7. -/
def fromReply : Array (BitVec 8) := #[
    0x83#8, 0x02#8, 0x05#8, 0x00#8, 0x23#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x15#8,
    0x00#8, 0xa3#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x25#8, 0x00#8, 0x23#8, 0x81#8,
    0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x35#8, 0x00#8, 0xa3#8, 0x81#8, 0x53#8, 0x00#8, 0x83#8,
    0x02#8, 0x45#8, 0x00#8, 0x23#8, 0x82#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x55#8, 0x00#8,
    0xa3#8, 0x82#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x65#8, 0x00#8, 0x23#8, 0x83#8, 0x53#8,
    0x00#8, 0x83#8, 0x02#8, 0x75#8, 0x00#8, 0xa3#8, 0x83#8, 0x53#8, 0x00#8, 0x21#8, 0x05#8,
    0xa1#8, 0x03#8, 0xe3#8, 0x1e#8, 0xa3#8, 0xfa#8]

/-- The loop with its source in register 8 and its destination in register 7. -/
def fromLocal : Array (BitVec 8) := #[
    0x83#8, 0x02#8, 0x04#8, 0x00#8, 0x23#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x14#8,
    0x00#8, 0xa3#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x24#8, 0x00#8, 0x23#8, 0x81#8,
    0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x34#8, 0x00#8, 0xa3#8, 0x81#8, 0x53#8, 0x00#8, 0x83#8,
    0x02#8, 0x44#8, 0x00#8, 0x23#8, 0x82#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x54#8, 0x00#8,
    0xa3#8, 0x82#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x64#8, 0x00#8, 0x23#8, 0x83#8, 0x53#8,
    0x00#8, 0x83#8, 0x02#8, 0x74#8, 0x00#8, 0xa3#8, 0x83#8, 0x53#8, 0x00#8, 0x21#8, 0x04#8,
    0xa1#8, 0x03#8, 0xe3#8, 0x1e#8, 0x83#8, 0xfa#8]

/-- The loop that sets 32 bytes from register 5 to zero. -/
def zeros : Array (BitVec 8) := #[
    0x23#8, 0x80#8, 0x02#8, 0x00#8, 0xa3#8, 0x80#8, 0x02#8, 0x00#8, 0x23#8, 0x81#8, 0x02#8,
    0x00#8, 0xa3#8, 0x81#8, 0x02#8, 0x00#8, 0x23#8, 0x82#8, 0x02#8, 0x00#8, 0xa3#8, 0x82#8,
    0x02#8, 0x00#8, 0x23#8, 0x83#8, 0x02#8, 0x00#8, 0xa3#8, 0x83#8, 0x02#8, 0x00#8, 0xa1#8,
    0x02#8, 0xe3#8, 0x1f#8, 0x53#8, 0xfc#8]

variable {p : Permissions} {b d src v w pc : Word} {r : Nat → Word} {m : Memory} {k : Nat}
  {code : Array (BitVec 8)} {post : State → Prop}

/-- One round of a copy loop from the address in register `x` to the address in register `y`. -/
def Round (p : Permissions) (b : Word) (code : Array (BitVec 8)) (x y : Nat) : Prop :=
  ∀ (r : Nat → Word) (m : Memory), Mapped b code m → DisjointRead (r y) 8 (r x) 8 →
    Span p.readable (r x) 8 → Span p.writable (r y) 8 →
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = (if r x + 8 = r 6 then b + 72 else b) ∧ u.regs x = r x + 8 ∧ u.regs y = r y + 8 ∧
        (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = r k) ∧
        u.mem = storeLE 8 m (r y) (readLE m (r x) 8)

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

/-- A byte of the source word. -/
private theorem part (small : k < 8) :
    ((m (src + word k)).signExtend 64).truncate 8 = ((readLE m src 8) >>> (8 * k)).truncate 8 := by
  simp only [readLE, word]
  interval_cases k <;> bv_decide

/-- The round copies the byte at offset `k`. -/
private theorem copy (ex : TextAccess p b code.size) (apart : DisjointRead d 8 src 8)
    (read : Span p.readable src 8) (write : Span p.writable d 8)
    (text : Mapped b code (storeLE k m d (readLE m src 8)))
    (run : Mapped b code (storeLE (k + 1) m d (readLE m src 8)) →
      CheckedArrives p ⟨pc, r, storeLE (k + 1) m d (readLE m src 8)⟩ post)
    (small : k < 8 := by decide) :
    DataAccess p.readable (src + word k) 1 ∧ DataAccess p.writable (d + word k) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 (storeLE k m d (readLE m src 8)) (d + word k)
        ((storeLE k m d (readLE m src 8) (src + word k)).signExtend 64)⟩ post := by
  have kept : storeLE k m d (readLE m src 8) (src + word k) = m (src + word k) := by
    refine ite_eq_right ?_
    have := apart k small
    have eq : src + word k - d = src + BitVec.ofNat 64 k - d := rfl
    rw [eq]
    omega
  have access : DataAccess p.writable (d + word k) 1 :=
    ⟨Nat.mod_one _, write.field k 1 (by omega)⟩
  refine ⟨⟨Nat.mod_one _, read.field k 1 (by omega)⟩, access, ?_⟩
  have next := (putCode (pc := pc) (r := r) (post := post) text ex access (v :=
    (storeLE k m d (readLE m src 8) (src + word k)).signExtend 64) fun text => ?_).2
  · exact next
  rw [grow small (by rw [kept]; exact part small)] at text ⊢
  exact run text

/-- The round copies the first byte. -/
private theorem head (ex : TextAccess p b code.size) (apart : DisjointRead d 8 src 8)
    (read : Span p.readable src 8) (write : Span p.writable d 8) (text : Mapped b code m)
    (run : Mapped b code (storeLE 1 m d (readLE m src 8)) →
      CheckedArrives p ⟨pc, r, storeLE 1 m d (readLE m src 8)⟩ post) :
    DataAccess p.readable src 1 ∧ DataAccess p.writable d 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 m d ((m src).signExtend 64)⟩ post := by
  have all := copy (k := 0) (r := r) (pc := pc) ex apart read write text run
  rwa [show src + word 0 = src from BitVec.add_zero _,
    show d + word 0 = d from BitVec.add_zero _] at all

local macro "round" text:ident ex:ident apart:ident read:ident write:ident : tactic => `(tactic| (
  refine from_pc (BitVec.add_zero b).symm ?_
  dsimp only
  rv_window $text $ex
  refine head $ex $apart $read $write $text fun text => ?_
  rv_window text $ex
  refine copy (k := 1) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 2) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 3) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 4) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 5) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 6) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex
  refine copy (k := 7) $ex $apart $read $write text (fun text => ?_)
  rv_window text $ex))

/-- The branch at the end of a round goes back unless the round was the last. -/
private theorem side {c : Prop} [Decidable c] {x y low high back : Word}
    (same : c ↔ x = y) (loop : low + back = 0) :
    (if (y != x) = true then b + (low + back) else b + high) =
      if c then b + high else b := by
  by_cases eq : x = y
  · rw [ite_eq_left (same.mpr eq), ite_eq_right (by simp [eq])]
  rw [ite_eq_right (mt same.mp eq), ite_eq_left (by simpa using Ne.symm eq), loop]
  exact BitVec.add_zero b

/-- A round from register 7 to register 10. -/
theorem roundLow (ex : TextAccess p b fromLow.size) : Round p b fromLow 7 10 := by
  intro r m text apart read write
  round text ex apart read write
  exact ⟨_, .refl, side Iff.rfl (by decide), rfl, rfl, fun k a b c => by simp [put_apply, a, b, c],
    rfl⟩

/-- A round from register 10 to register 7. -/
theorem roundReply (ex : TextAccess p b fromReply.size) : Round p b fromReply 10 7 := by
  intro r m text apart read write
  round text ex apart read write
  exact ⟨_, .refl, side Iff.rfl (by decide), rfl, rfl, fun k a b c => by simp [put_apply, a, b, c],
    rfl⟩

/-- A round from register 8 to register 7. -/
theorem roundLocal (ex : TextAccess p b fromLocal.size) : Round p b fromLocal 8 7 := by
  intro r m text apart read write
  round text ex apart read write
  exact ⟨_, .refl, side Iff.rfl (by decide), rfl, rfl, fun k a b c => by simp [put_apply, a, b, c],
    rfl⟩

/-- Four words from the lowest address. -/
def store4 (m : Memory) (d : Word) (w : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m d (w 0)) (d + 8) (w 1)) (d + 16) (w 2)) (d + 24)
    (w 3)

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

/-- A copy loop stores the four words of its source. -/
theorem Round.loop {x y : Nat} (round : Round p b code x y) (ex : TextAccess p b code.size)
    (text : Mapped b code m) (stop : r 6 = r x + 32) (apart : DisjointRead (r y) 32 (r x) 32)
    (read : Span p.readable (r x) 32) (write : Span p.writable (r y) 32)
    (other : x ≠ 6 ∧ y ≠ 6 := by decide) :
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = b + 72 ∧ (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = r k) ∧
        u.mem = store4 m (r y) fun i => readLE m (r x + word (8 * i)) 8 := by
  have turn (i : Nat) (small : i < 4) (r' : Nat → Word) (q : Memory) (text : Mapped b code q)
      (rx : r' x = r x + word (8 * i)) (ry : r' y = r y + word (8 * i)) (r6 : r' 6 = r x + 32)
      (same : readLE q (r x + word (8 * i)) 8 = readLE m (r x + word (8 * i)) 8) :
      CheckedArrives p ⟨b, r', q⟩ fun u => u.pc = (if i = 3 then b + 72 else b) ∧
        u.regs x = r x + word (8 * (i + 1)) ∧ u.regs y = r y + word (8 * (i + 1)) ∧
        (∀ k, k ≠ 5 → k ≠ x → k ≠ y → u.regs k = r' k) ∧ Mapped b code u.mem ∧
        u.mem = storeLE 8 q (r y + word (8 * i)) (readLE m (r x + word (8 * i)) 8) := by
    have w : Span p.writable (r y + word (8 * i)) 8 := write.field _ 8 (by omega)
    obtain ⟨u, run, upc, ux, uy, keep, um⟩ := round r' q text
      (by rw [rx, ry]; exact (apart.field (8 * i) 8 (by omega)).storeField (8 * i) 8 (by omega))
      (by rw [rx]; exact read.field _ 8 (by omega)) (by rw [ry]; exact w)
    rw [rx, ry, same] at um
    refine ⟨u, run, ?_, by rw [ux, rx, more _ _ small], by rw [uy, ry, more _ _ small], keep,
      ?_, um⟩
    · rw [upc, rx, r6, more _ _ small]
      exact if_congr (last _ _ small) rfl rfl
    · rw [um]
      exact text.afterStore 8 _ (codeAway w ex.2)
  have away (i j : Nat) (hi : i < 4) (hj : j < 4) (v : Word) (q : Memory) :
      readLE (storeLE 8 q (r y + word (8 * j)) v) (r x + word (8 * i)) 8 =
        readLE q (r x + word (8 * i)) 8 :=
    ((apart.field (8 * i) 8 (by omega)).storeField (8 * j) 8 (by omega)).read_store q v
  have nil (a : Word) : a = a + word (8 * 0) := (BitVec.add_zero a).symm
  obtain ⟨⟨p1, r1, m1⟩, t1, h1, x1, y1, k1, c1, e1⟩ :=
    turn 0 (by decide) r m text (nil _) (nil _) stop rfl
  dsimp only at h1 x1 y1 k1 c1 e1
  obtain rfl : p1 = b := h1
  obtain ⟨⟨p2, r2, m2⟩, t2, h2, x2, y2, k2, c2, e2⟩ := turn 1 (by decide) r1 m1 c1 x1 y1
    ((k1 6 (by decide) other.1.symm other.2.symm).trans stop) (by rw [e1, away 1 0] <;> decide)
  dsimp only at h2 x2 y2 k2 c2 e2
  obtain rfl : p2 = p1 := h2
  obtain ⟨⟨p3, r3, m3⟩, t3, h3, x3, y3, k3, c3, e3⟩ := turn 2 (by decide) r2 m2 c2 x2 y2
    ((k2 6 (by decide) other.1.symm other.2.symm).trans
      ((k1 6 (by decide) other.1.symm other.2.symm).trans stop))
    (by rw [e2, e1, away 2 1, away 2 0] <;> decide)
  dsimp only at h3 x3 y3 k3 c3 e3
  obtain rfl : p3 = p2 := h3
  obtain ⟨u, t4, h4, x4, y4, k4, c4, e4⟩ := turn 3 (by decide) r3 m3 c3 x3 y3
    ((k3 6 (by decide) other.1.symm other.2.symm).trans
      ((k2 6 (by decide) other.1.symm other.2.symm).trans
        ((k1 6 (by decide) other.1.symm other.2.symm).trans stop)))
    (by rw [e3, e2, e1, away 3 2, away 3 1, away 3 0] <;> decide)
  refine ⟨u, t1.trans (t2.trans (t3.trans t4)), h4, fun k a b c =>
    (k4 k a b c).trans ((k3 k a b c).trans ((k2 k a b c).trans (k1 k a b c))), ?_⟩
  rw [e4, e3, e2, e1, store4, ← nil (r y)]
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
private theorem wipe (ex : TextAccess p b zeros.size) (text : Mapped b zeros m)
    (write : Span p.writable (r 5) 8) :
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = (if r 5 + 8 = r 6 then b + 38 else b) ∧ u.regs 5 = r 5 + 8 ∧
        (∀ k, k ≠ 5 → u.regs k = r k) ∧ u.mem = storeLE 8 m (r 5) 0 := by
  refine from_pc (BitVec.add_zero b).symm ?_
  dsimp only
  rv_window text ex
  have first := clear (k := 0) (r := r) (pc := b + 4#64) (m := m) (post := fun u =>
      u.pc = (if r 5 + 8 = r 6 then b + 38 else b) ∧ u.regs 5 = r 5 + 8 ∧
        (∀ k, k ≠ 5 → u.regs k = r k) ∧ u.mem = storeLE 8 m (r 5) 0) ex write text fun text => ?_
  · rwa [show r 5 + word 0 = r 5 from BitVec.add_zero _] at first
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
theorem zero (ex : TextAccess p b zeros.size) (text : Mapped b zeros m) (stop : r 6 = r 5 + 32)
    (write : Span p.writable (r 5) 32) :
    CheckedArrives p ⟨b, r, m⟩ fun u =>
      u.pc = b + 38 ∧ (∀ k, k ≠ 5 → u.regs k = r k) ∧ u.mem = store4 m (r 5) fun _ => 0 := by
  have turn (i : Nat) (small : i < 4) (r' : Nat → Word) (q : Memory) (text : Mapped b zeros q)
      (r5 : r' 5 = r 5 + word (8 * i)) (r6 : r' 6 = r 5 + 32) :
      CheckedArrives p ⟨b, r', q⟩ fun u => u.pc = (if i = 3 then b + 38 else b) ∧
        u.regs 5 = r 5 + word (8 * (i + 1)) ∧ (∀ k, k ≠ 5 → u.regs k = r' k) ∧
        Mapped b zeros u.mem ∧ u.mem = storeLE 8 q (r 5 + word (8 * i)) 0 := by
    have w : Span p.writable (r 5 + word (8 * i)) 8 := write.field _ 8 (by omega)
    obtain ⟨u, run, upc, u5, keep, um⟩ := wipe (r := r') ex text (by rw [r5]; exact w)
    rw [r5] at um
    refine ⟨u, run, ?_, by rw [u5, r5, more _ _ small], keep, ?_, um⟩
    · rw [upc, r5, r6, more _ _ small]
      exact if_congr (last _ _ small) rfl rfl
    rw [um]
    exact text.afterStore 8 _ (codeAway w ex.2)
  have nil (a : Word) : a = a + word (8 * 0) := (BitVec.add_zero a).symm
  obtain ⟨⟨p1, r1, m1⟩, t1, h1, x1, k1, c1, e1⟩ := turn 0 (by decide) r m text (nil _) stop
  dsimp only at h1 x1 k1 c1 e1
  obtain rfl : p1 = b := h1
  obtain ⟨⟨p2, r2, m2⟩, t2, h2, x2, k2, c2, e2⟩ := turn 1 (by decide) r1 m1 c1 x1
    ((k1 6 (by decide)).trans stop)
  dsimp only at h2 x2 k2 c2 e2
  obtain rfl : p2 = p1 := h2
  obtain ⟨⟨p3, r3, m3⟩, t3, h3, x3, k3, c3, e3⟩ := turn 2 (by decide) r2 m2 c2 x2
    ((k2 6 (by decide)).trans ((k1 6 (by decide)).trans stop))
  dsimp only at h3 x3 k3 c3 e3
  obtain rfl : p3 = p2 := h3
  obtain ⟨u, t4, h4, x4, k4, c4, e4⟩ := turn 3 (by decide) r3 m3 c3 x3
    ((k3 6 (by decide)).trans ((k2 6 (by decide)).trans ((k1 6 (by decide)).trans stop)))
  refine ⟨u, t1.trans (t2.trans (t3.trans t4)), h4, fun k a =>
    (k4 k a).trans ((k3 k a).trans ((k2 k a).trans (k1 k a))), ?_⟩
  rw [e4, e3, e2, e1, store4, ← nil (r 5)]
  rfl

end BtcLean.Impl.ISA.RV64.ByteLoop

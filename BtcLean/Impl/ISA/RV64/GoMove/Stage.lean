import BtcLean.Impl.ISA.BlockImages.GoMoveRV64
import BtcLean.Impl.ISA.RV64.GoMove.Call
import BtcLean.Impl.ISA.RV64.GoMove.Even
import BtcLean.Impl.ISA.RV64.WideGo
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The stages of memmove on RV64

  `runtime.memmove` copies the bytes in pieces of 64, 32, 16, 8, 4 and 1
  bytes. It starts at the end of the ranges if the destination has the higher
  address. The two ranges may overlap.

  Checked claims:
  * One piece takes a stage to the next one. No piece reads a byte that an
    earlier piece wrote.
  * A loop over pieces of one size ends with less than one piece.
-/

namespace BtcLean.Impl.ISA.RV64.GoMove

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The offset where the pointers are, if `k` of `n` bytes remain. -/
def place (n k : Nat) : Bool → Nat
  | true => n - k
  | false => k

/-- The byte at the offset `i` was copied, if `k` of `n` bytes remain. -/
def Done (n k i : Nat) : Bool → Prop
  | true => i + k < n
  | false => k ≤ i

/-- The state when `k` bytes remain. The call started with the registers `r` and
the memory `m`. -/
structure Stage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) (up : Bool) (k : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code is loaded. -/
  code : Loaded p (GoMoveRV64.image .memmove) heap
  /-- Not more than all bytes remain. -/
  le : k ≤ n
  /-- A0 points into the destination. -/
  u10 : u 10 = r 10 + BitVec.ofNat 64 (place n k up)
  /-- A1 points to the same offset of the source. -/
  u11 : u 11 = r 11 + BitVec.ofNat 64 (place n k up)
  /-- A2 has the number of remaining bytes. -/
  u12 : u 12 = BitVec.ofNat 64 k
  /-- The function does not use these registers. -/
  kept : Keeps [1, 2, 27] u r
  /-- The copied bytes. -/
  copied : ∀ i < n, Done n k i up → heap (r 10 + BitVec.ofNat 64 i) = m (r 11 + BitVec.ofNat 64 i)
  /-- All other bytes are unchanged. -/
  other : ∀ x, (∀ i < n, Done n k i up → x ≠ r 10 + BitVec.ofNat 64 i) → heap x = m x

variable {p : Permissions} {lib : Library} {m heap out : Memory} {r u v : Nat → Word}
  {n k c : Nat} {up : Bool} {post : State → Prop}

private theorem offset_inj {a : Word} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j) : i = j := by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- A source byte that remains is not a destination byte that was written. -/
private theorem Call.fresh (call : Call p r n up) {i j : Nat} (lt : i < n) (lt' : j < n)
    (rest : ¬Done n k i up) (done : Done n k j up) :
    r 11 + BitVec.ofNat 64 i ≠ r 10 + BitVec.ofNat 64 j := by
  have one := call.src.read.1
  have two := call.dst.read.1
  have small := call.small
  have order := call.order
  intro eq
  have eq := congrArg BitVec.toNat eq
  dsimp only at one two
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  cases up <;> simp only [Done, Bool.false_eq_true, ite_true, ite_false] at rest done order <;>
    omega

/-- The offset of a piece of `c` bytes. -/
def piece (n k c : Nat) : Bool → Nat
  | true => n - k
  | false => k - c

/-- The next piece. -/
theorem Stage.next (stage : Stage p m r n up k u heap) (call : Call p r n up) (le : c ≤ k)
    (v10 : v 10 = r 10 + BitVec.ofNat 64 (place n (k - c) up))
    (v11 : v 11 = r 11 + BitVec.ofNat 64 (place n (k - c) up))
    (v12 : v 12 = u 12 - BitVec.ofNat 64 c) (kept : Keeps [1, 2, 27] v u)
    (changes : Changes [(r 10 + BitVec.ofNat 64 (piece n k c up), c)] heap out)
    (copy : Copy heap out (r 10 + BitVec.ofNat 64 (piece n k c up))
      (r 11 + BitVec.ofNat 64 (piece n k c up)) c) : Stage p m r n up (k - c) v out := by
  have small := call.small
  have most := stage.le
  have part (i : Nat) : Done n (k - c) i up ↔
      Done n k i up ∨ (i < n ∧ ∃ j < c, i = piece n k c up + j) ∨ (n ≤ i ∧ up = false) := by
    cases up <;> simp only [Done, piece]
    · constructor
      · intro h
        by_cases old : k ≤ i
        · exact .inl old
        · exact .inr (.inl ⟨by omega, i - (k - c), by omega, by omega⟩)
      · rintro (h | ⟨_, j, lt, rfl⟩ | h) <;> omega
    · constructor
      · intro h
        by_cases old : i + k < n
        · exact .inl old
        · exact .inr (.inl ⟨by omega, i - (n - k), by omega, by omega⟩)
      · rintro (h | ⟨_, j, lt, rfl⟩ | ⟨_, h⟩)
        · omega
        · omega
        · exact absurd h (by decide)
  have fits (j : Nat) (lt : j < c) : piece n k c up + j < n := by
    cases up <;> simp only [piece] <;> omega
  have rest (j : Nat) (lt : j < c) : ¬Done n k (piece n k c up + j) up := by
    cases up <;> simp only [piece, Done] <;> omega
  have same (i : Nat) (lt : i < n) (no : ¬∃ j < c, i = piece n k c up + j) :
      out (r 10 + BitVec.ofNat 64 i) = heap (r 10 + BitVec.ofNat 64 i) := by
    refine changes _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit => ?_))
    obtain ⟨j, lt', eq⟩ := hit.offset
    dsimp only at lt' eq
    rw [Tokenizer.word, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have := fits j lt'
    exact no ⟨j, lt', (offset_inj (by omega) (by omega) eq).symm⟩
  have owns : Span p.writable (r 10 + BitVec.ofNat 64 (piece n k c up)) c :=
    call.dst.write.field _ _ (by cases up <;> simp only [piece] <;> omega)
  refine ⟨stage.code.frozen (.changes changes (List.forall_mem_singleton.mpr owns)), by omega,
    v10, v11, ?_, fun j mem => (kept j mem).trans (stage.kept j mem),
    fun i lt done => ?_, fun x free => ?_⟩
  · rw [v12, stage.u12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · by_cases new : ∃ j < c, i = piece n k c up + j
    · obtain ⟨j, lt', rfl⟩ := new
      have := copy j lt'
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [this]
      exact stage.other _ fun i lt'' old => call.fresh lt lt'' (rest j lt') old
    · rw [same i lt new]
      rcases (part i).mp done with old | ⟨_, new'⟩ | ⟨ge, _⟩
      · exact stage.copied i lt old
      · exact absurd new' new
      · omega
  · have old : heap x = m x := stage.other x fun i lt done => free i lt ((part i).mpr (.inl done))
    refine (changes x (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit => ?_))).trans old
    obtain ⟨j, lt', rfl⟩ := hit.offset
    dsimp only at lt'
    refine free _ (fits j lt') ((part _).mpr (.inr (.inl ⟨fits j lt', j, lt', rfl⟩))) ?_
    dsimp only
    rw [Tokenizer.word, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The next piece of a copy that starts at the low end. -/
theorem Stage.next_up (stage : Stage p m r n true k u heap) (call : Call p r n true) (le : c ≤ k)
    (v10 : v 10 = u 10 + BitVec.ofNat 64 c)
    (v11 : v 11 = u 11 + BitVec.ofNat 64 c) (v12 : v 12 = u 12 - BitVec.ofNat 64 c)
    (kept : Keeps [1, 2, 27] v u) (changes : Changes [(u 10, c)] heap out)
    (copy : Copy heap out (u 10) (u 11) c) : Stage p m r n true (k - c) v out := by
  have most := stage.le
  have at_ : place n (k - c) true = place n k true + c := by
    simp only [place]
    omega
  refine stage.next call le ?_ ?_ v12 kept ?_ ?_
  · rw [v10, stage.u10, at_, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [v11, stage.u11, at_, BitVec.ofNat_add, BitVec.add_assoc]
  · rwa [stage.u10] at changes
  · rwa [stage.u10, stage.u11] at copy

/-- The next piece of a copy that starts at the high end. -/
theorem Stage.next_down (stage : Stage p m r n false k u heap) (call : Call p r n false)
    (le : c ≤ k)
    (v10 : v 10 = u 10 - BitVec.ofNat 64 c) (v11 : v 11 = u 11 - BitVec.ofNat 64 c)
    (v12 : v 12 = u 12 - BitVec.ofNat 64 c) (kept : Keeps [1, 2, 27] v u)
    (changes : Changes [(u 10 - BitVec.ofNat 64 c, c)] heap out)
    (copy : Copy heap out (u 10 - BitVec.ofNat 64 c) (u 11 - BitVec.ofNat 64 c) c) :
    Stage p m r n false (k - c) v out := by
  have back (a : Word) : a + BitVec.ofNat 64 k - BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (k - c) := by
    conv_lhs => rw [show k = k - c + c by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have u10 : u 10 = r 10 + BitVec.ofNat 64 k := stage.u10
  have u11 : u 11 = r 11 + BitVec.ofNat 64 k := stage.u11
  rw [u10, back] at v10 changes copy
  rw [u11, back] at v11 copy
  exact stage.next call le v10 v11 v12 kept changes copy

/-- The next piece of a copy from the low end can be read and written. -/
theorem Stage.reach_up (stage : Stage p m r n true k u heap) (call : Call p r n true)
    (le : c ≤ k) :
    Shown p.readable 1 (u 11, c) ∧ Owned p.readable p.writable 1 (u 10, c) := by
  have most := stage.le
  have fits : n - k + c ≤ n := by omega
  rw [stage.u10, stage.u11]
  exact ⟨⟨Nat.mod_one _, call.src.read.field _ _ fits⟩, ⟨Nat.mod_one _,
    call.dst.read.field _ _ fits⟩, call.dst.write.field _ _ fits⟩

/-- The next piece of a copy from the high end can be read and written. -/
theorem Stage.reach_down (stage : Stage p m r n false k u heap) (call : Call p r n false)
    (le : c ≤ k) : Shown p.readable 1 (u 11 - BitVec.ofNat 64 c, c) ∧
      Owned p.readable p.writable 1 (u 10 - BitVec.ofNat 64 c, c) := by
  have most := stage.le
  have fits : k - c + c ≤ n := by omega
  have back (a : Word) : a + BitVec.ofNat 64 k - BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (k - c) := by
    conv_lhs => rw [show k = k - c + c by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  rw [show u 10 = r 10 + BitVec.ofNat 64 k from stage.u10,
    show u 11 = r 11 + BitVec.ofNat 64 k from stage.u11, back, back]
  exact ⟨⟨Nat.mod_one _, call.src.read.field _ _ fits⟩, ⟨Nat.mod_one _,
    call.dst.read.field _ _ fits⟩, call.dst.write.field _ _ fits⟩

/-- The first stage. -/
theorem Stage.first (code : Loaded p (GoMoveRV64.image .memmove) m)
    (u10 : u 10 = r 10 + BitVec.ofNat 64 (place n n up))
    (u11 : u 11 = r 11 + BitVec.ofNat 64 (place n n up)) (u12 : u 12 = BitVec.ofNat 64 n)
    (kept : Keeps [1, 2, 27] u r) : Stage p m r n up n u m where
  code := code
  le := le_rfl
  u10 := u10
  u11 := u11
  u12 := u12
  kept := kept
  copied i lt done := by cases up <;> simp only [Done] at done <;> omega
  other _ _ := rfl

/-- The number of remaining bytes for signed comparisons. -/
theorem Stage.count (stage : Stage p m r n up k u heap) (call : Call p r n up) :
    (u 12).toInt = k := by
  have small := call.small
  have := stage.le
  rw [stage.u12, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  omega

/-- The number of remaining bytes is zero. -/
theorem Stage.zero (stage : Stage p m r n up k u heap) (call : Call p r n up) :
    u 12 = 0#64 ↔ k = 0 := by
  have small := call.small
  have := stage.le
  rw [stage.u12, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The branch at the end of a loop. -/
theorem Stage.again (stage : Stage p m r n up k u heap) (call : Call p r n up) (le : c ≤ k)
    {s : Int} {e a b : Word} (size : s = c) (back : Nat.beq ((e.toNat + c) % 2 ^ 64) 0 = true) :
    (if s ≤ (u 12 + e).toInt then a else b) = if c ≤ k - c then a else b := by
  have small := call.small
  have most := stage.le
  have back := Nat.eq_of_beq_eq_true back
  have rest : u 12 + e = BitVec.ofNat 64 (k - c) := by
    apply BitVec.eq_of_toNat_eq
    rw [stage.u12, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [size, rest, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  omega

/-- The stage does not depend on the other registers. -/
theorem Stage.regs (stage : Stage p m r n up k u heap) (v10 : v 10 = u 10) (v11 : v 11 = u 11)
    (v12 : v 12 = u 12) (kept : Keeps [1, 2, 27] v u) : Stage p m r n up k v heap :=
  { stage with
    u10 := v10.trans stage.u10
    u11 := v11.trans stage.u11
    u12 := v12.trans stage.u12
    kept := fun j mem => (kept j mem).trans (stage.kept j mem) }

/-- The number of remaining bytes can be in the register already. -/
theorem Stage.other_count {x : Word} (stage : Stage p m r n up k (put u 12 x) heap)
    (u12 : u 12 = BitVec.ofNat 64 k) : Stage p m r n up k u heap :=
  stage.regs (by rv_fact) (by rv_fact) (u12.trans stage.u12.symm) (by rv_keeps)

/-- An aligned range that can be read. -/
theorem shown_even {a : Word} {read : Word → Prop} (h : Shown read 1 (a, c))
    (even : a.toNat % 8 = 0) : Shown read 8 (a, c) := ⟨even, h.read⟩

/-- An aligned range that can be written. -/
theorem owned_even {a : Word} {read write : Word → Prop} (h : Owned read write 1 (a, c))
    (even : a.toNat % 8 = 0) : Owned read write 8 (a, c) := ⟨⟨even, h.read⟩, h.write⟩

private theorem number_bytes {a b : Word} : ∀ {c : Nat},
    number out a c = number heap b c → Copy heap out a b c
  | 0, _ => copy_zero
  | c + 1, h => by
    have one := number_lt out a c
    have two := number_lt heap b c
    have pos : 0 < 256 ^ c := Nat.pow_pos (by decide)
    rw [number, number] at h
    have top := congrArg (· / 256 ^ c) h
    simp only [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt one, Nat.div_eq_of_lt two,
      Nat.zero_add] at top
    rw [top] at h
    intro i lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact number_bytes (Nat.add_right_cancel h) i lt
    · exact BitVec.eq_of_toNat_eq top

/-- A range that was copied in words. -/
theorem copy_words {a b : Word} {w : Nat} (h : ∀ i < w,
    readLE out (a + BitVec.ofNat 64 (8 * i)) 8 = readLE heap (b + BitVec.ofNat 64 (8 * i)) 8) :
    Copy heap out a b (8 * w) := by
  intro i lt
  have word := congrArg BitVec.toNat (h (i / 8) (by omega))
  rw [readLE_toNat _ _ le_rfl, readLE_toNat _ _ le_rfl] at word
  have := number_bytes word (i % 8) (by omega)
  rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- A range that was copied in bytes. -/
theorem copy_bytes {a b : Word} (h : ∀ i < c, readLE out (a + BitVec.ofNat 64 i) 1 =
    (((heap (b + BitVec.ofNat 64 i)).signExtend 64 >>> 0).setWidth 8).setWidth 64) :
    Copy heap out a b c := by
  intro i lt
  have := h i lt
  rw [BitVec.ushiftRight_zero, readLE, readLE] at this
  simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.add_zero] at this
  generalize out (a + BitVec.ofNat 64 i) = x at this
  generalize heap (b + BitVec.ofNat 64 i) = y at this
  bv_decide

/-- A loop over pieces of `c` bytes. -/
theorem Stage.loop {I : (Nat → Word) → Prop} {head exit : Word} (some : 0 < c)
    (body : ∀ k u heap, Stage p m r n up k u heap → I u → c ≤ k →
      (∀ pc v out, pc = (if c ≤ k - c then head else exit) → Stage p m r n up (k - c) v out →
        I v → Leads p lib ⟨pc, v, out⟩ post) →
      Leads p lib ⟨head, u, heap⟩ post)
    (rest : ∀ k u heap, Stage p m r n up k u heap → I u → k < c →
      Leads p lib ⟨exit, u, heap⟩ post) :
    ∀ k u heap, Stage p m r n up k u heap → I u → c ≤ k → Leads p lib ⟨head, u, heap⟩ post := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u heap stage fact le
    refine body k u heap stage fact le fun pc v out at_ next fact' => ?_
    subst at_
    split
    · exact ih (k - c) (by omega) v out next fact' ‹_›
    · exact rest (k - c) v out next fact' (by omega)

/-- The function has returned after the copy. -/
def Moved (r : Nat → Word) (m : Memory) (n : Nat) : State → Prop :=
  GoReturned ⟨532416#64, r, m⟩ [(r 10, n)] fun _ heap => Copy m heap (r 10) (r 11) n

/-- The function returns when no byte remains. -/
theorem Stage.finish (stage : Stage p m r n up 0 u heap) (call : Call p r n up) :
    Leads p lib ⟨533228#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  have kept := stage.kept
  have link := call.link
  simp only [GoMoveRV64.image] at code
  have changes : Changes [(r 10, n)] m heap := fun x out => by
    refine stage.other x fun i lt _ eq => ?_
    subst eq
    exact outside_iff.mp out _ (.head _) (hits_offset lt)
  rv_run code
  rv_go_return
  exact fun i lt => stage.copied i lt (by cases up <;> simp only [Done] <;> omega)

end BtcLean.Impl.ISA.RV64.GoMove

import BtcLean.Impl.ISA.RV64.SegwitAmount

/-!
  # The end of the btcd BIP143 serializer on RV64

  The last two fields are the lock time and the hash type. The serializer
  splits the hash type into bytes before it writes the lock time. Then it
  returns without an error.

  Checked claims:
  * The appended bytes are the encodings of the two fields.
  * The routine returns to its caller with the saved link.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z link : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The fields with three bytes of the hash type. -/
local notation "split" => (60, 4, high (typeWord v) 24) :: (64, 4, high (typeWord v) 16) ::
  (68, 4, high (typeWord v) 8) :: base link tab d o z v

private theorem high_low (v : Args) (k : Nat) (cases : k = 8 ∨ k = 16 ∨ k = 24) (q : Memory)
    (a : Word) : readLE (storeLE 4 q a (high (typeWord v) k)) a 4 = high (typeWord v) k := by
  refine (slot_four _ _ _).trans ?_
  unfold high typeWord
  rcases cases with rfl | rfl | rfl <;> bv_decide

/-- The serializer appends the lock time. -/
theorem Stage.lockTime (h : Stage' (here + 1158) (base link tab d o z v) cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 4 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1232) split cost (size + 4)
      (msg ++ Codec.encode (TxRead.body start v.tx).lockTime) t → Served p lib post t) :
    Served p lib post s := by
  have frame := h.seat.frame
  have field := env.header 56 4 (by decide) (.inl rfl) rfl
  have whole := env.header 56 8 (by decide) (.inr rfl) rfl
  have at_ : readLE s.mem (v.tx + 56) 4 = readLE start (v.tx + 56) 4 := frame.read field.2
  have txAt : readLE s.mem (sp + 128) 8 = v.tx := h.seat.holds (128, 8, v.tx) (by field_mem)
  have typeAt : readLE s.mem (sp + 56) 4 = typeWord v :=
    h.seat.holds (56, 4, typeWord v) (by field_mem)
  have cellAt : readLE s.mem (sp + 184) 8 = o := h.seat.holds (184, 8, o) (by field_mem)
  have gap (off : Nat) (low : off + 4 ≤ 184) : DisjointRead (sp + word off) 4 (sp + 184) 8 :=
    frame.clear (l := off) (n := 4) (off := 184) (k := 8) (.inl low) (by decide : 184 + 8 ≤ 224)
      (by dsimp only; omega)
  refine .block (storeLock (r := s.regs) h.seat env.code h.stack txAt typeAt cellAt field.1
    (part h.cell.1.write) (gap 68 (by decide)) (gap 64 (by decide)) (gap 60 (by decide))
    |> from_pc h.pc) fun t ⟨tpc, t2, t27, t11, tm⟩ => ?_
  obtain ⟨m1, e1⟩ : ∃ m1, m1 = storeLE 4 s.mem (sp + 68) (high (typeWord v) 8) := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m2, m2 = storeLE 4 m1 (sp + 64) (high (typeWord v) 16) := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m3, m3 = storeLE 4 m2 (sp + 60) (high (typeWord v) 24) := ⟨_, rfl⟩
  rw [← e1, ← e2, ← e3] at tm
  have pos : t.regs 2 = sp ∧ t.regs 27 = g := ⟨t2, t27.trans h.thread⟩
  have h1 := h.put (t := ⟨here + 1216, t.regs, m1⟩) (b := here + 1216) 68 4 _ (high (typeWord v) 8)
    e1 (of_decide_eq_true rfl) (by decide) (by rw [e1]; exact high_low v 8 (.inl rfl) _ _)
    ⟨rfl, pos⟩
  have h2 := h1.put (t := ⟨here + 1216, t.regs, m2⟩) (b := here + 1216) 64 4 _
    (high (typeWord v) 16) e2 (of_decide_eq_true rfl) (by decide)
    (by rw [e2]; exact high_low v 16 (.inr (.inl rfl)) _ _) ⟨rfl, pos⟩
  have h3 := h2.put (t := ⟨here + 1216, t.regs, m3⟩) (b := here + 1216) 60 4 _
    (high (typeWord v) 24) e3 (of_decide_eq_true rfl) (by decide)
    (by rw [e3]; exact high_low v 24 (.inr (.inr rfl)) _ _) ⟨rfl, pos⟩
  have writes : Changes [(o, 8)] m3 t.mem := by
    rw [tm]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have h4 := h3.object (t := t) h3.cell writes h.apart ⟨tpc, pos⟩
    (of_decide_eq_true rfl)
  have value : ShaReply.argument t.mem o 4 = Codec.encode (TxRead.body start v.tx).lockTime := by
    rw [tm]
    refine stored4 _ _ ?_
    rw [at_]
    change BitVec.truncate 32 (readLE start (v.tx + 56) 4) =
      BitVec.truncate 32 (readLE start (v.tx + 56) 8)
    simp only [readLE]
    bv_decide
  have sends := sendLockTime (r := t.regs) h4.seat env.code h4.stack h4.thread
    (h4.seat.holds (208, 8, tab) (by field_mem)) (h4.seat.holds (216, 8, d) (by field_mem))
    |> from_pc h4.pc
  rw [t11] at sends
  exact h4.emit env h4.cell (input := Codec.encode (TxRead.body start v.tx).lockTime)
    (show 4 ≤ 8 by decide) value sends (show 4 ≤ 8 by decide) (by decide) small
    (of_decide_eq_true rfl) next

/-- The serializer appends the hash type. -/
theorem Stage.hashType (h : Stage' (here + 1232) split cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 4 < 2 ^ 61)
    (next : ∀ t, Stage' (here + 1284) split cost (size + 4) (msg ++ Codec.encode v.hashType) t →
      Served p lib post t) : Served p lib post s := by
  have away (off : Nat) (fits : off + 4 ≤ 224) : DisjointRead o 4 (sp + word off) 4 :=
    fun j hj => Nat.le_trans (by decide)
      ((h.cell.1.frame h.seat.frame (off := off) (l := 4) fits).flip j (by omega))
  have same (k : Nat) (cases : k = 8 ∨ k = 16 ∨ k = 24) :
      (high (typeWord v) k).truncate 8 = (typeWord v >>> k).truncate 8 := by
    unfold high typeWord
    rcases cases with rfl | rfl | rfl <;> bv_decide
  refine h.through env (input := Codec.encode v.hashType) (show 4 ≤ 8 by decide)
    (storeType (r := s.regs) h.seat env.code h.stack
      (h.seat.holds (56, 4, typeWord v) (by field_mem)) (h.seat.holds (184, 8, o) (by field_mem))
      (h.seat.holds (68, 4, high (typeWord v) 8) (by field_mem))
      (h.seat.holds (64, 4, high (typeWord v) 16) (by field_mem))
      (h.seat.holds (60, 4, high (typeWord v) 24) (by field_mem)) (part h.cell.1.write)
      (away 68 (by decide)) (away 64 (by decide)) (away 60 (by decide)) (same 8 (.inl rfl))
      (same 16 (.inr (.inl rfl))) (same 24 (.inr (.inr rfl))) |> from_pc h.pc)
    (fun m => stored4 _ _ (by unfold typeWord; simp))
    (fun u hu => sendHashType (r := u.regs) hu.seat env.code hu.stack hu.thread
      (hu.seat.holds (208, 8, tab) (by field_mem)) (hu.seat.holds (216, 8, d) (by field_mem))
      |> from_pc hu.pc) (by decide) small (of_decide_eq_true rfl) (of_decide_eq_true rfl) next

/-- The serializer returns. -/
theorem Stage.leave (h : Stage' (here + 1284) l cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (linkAt : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s (fun u => u.pc = link ∧ u.regs 2 = sp + 200 ∧ u.regs 27 = g ∧
      u.mem = s.mem) := by
  have saved : readLE s.mem (sp + 0#64) 8 = link := h.seat.holds _ linkAt
  have text := env.code.now h.seat.frame
  have ex := env.code.1
  obtain ⟨pc, r, m⟩ := s
  obtain rfl : pc = _ := h.pc
  have stack : r 2 = sp := h.stack
  dsimp only at text ex
  rv_window text ex
  rw [stack]
  rw [show sp + 0#64 = sp from BitVec.add_zero _] at saved
  have read := h.seat.frame.load (off := 0) (by decide : 0 + 8 ≤ 224) (by decide)
  rw [show (StackArea.mk sp depth 224).sp + word 0 = sp from BitVec.add_zero _] at read
  exact ⟨read, by rw [saved]; exact even, rfl, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Segwit

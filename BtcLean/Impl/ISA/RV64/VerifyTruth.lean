import BtcLean.Impl.ISA.RV64.VerifyReject
import BtcLean.Impl.ISA.Core.Output
import BtcLean.Script.Bool

/-!
  # Testing a stack item in RV64 VerifyScript

  Core scans bytes from the beginning of the top stack element.
  A nonzero byte is enough unless it is the sign bit by itself
  in the final byte.

  Checked claims:
  * Each zero advances the checked index by one without overflow.
  * The first nonzero byte selects the true path except for negative zero.
  * The linked scan terminates at the branch selected by castToBool.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word word_pred extend_small)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base data stop : Word} {i n : Nat} {op : UInt8} {tail : List UInt8}

/-- The linked verifier prefix through the negative-zero branch. -/
def truthCode := region coreRV64VerifyScript 0 876

/-- The selected continuation depends on the Boolean value of the
stack item. The scan changes only its working registers. -/
def Choice (base : Word) (r : Nat → Word) (m : Memory) (value : Bool) (t : State) : Prop :=
  t.pc = (if value then base + 646 else base + 362) ∧ t.mem = m ∧
  ∀ j, j < 11 ∨ 15 < j → t.regs j = r j

/-- The loop tracks both the zero-extended index and its working copy. -/
def Index (r : Nat → Word) (data : Word) (n i : Nat) : Prop :=
  r 11 = word n ∧ r 12 = data ∧ r 14 = word i ∧ r 15 = word i

private theorem byteEq (x y : UInt8) : word x.toNat = word y.toNat ↔ x = y := by
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [← UInt8.toNat_inj]
  have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 8 := y.toBitVec.isLt
  omega

private theorem readItem (mapped : Text.Mapped base truthCode m)
    (ex : TextAccess p base truthCode.size)
    (view : ScriptRange m (data + word i) stop (op :: tail))
    (read : Span p.readable (data + word i) (op :: tail).length)
    (index : Index r data n i) :
    CheckedArrives p ⟨base + 630, r, m⟩ (fun t =>
      t.pc = (if op = 0 then base + 618 else base + 640) ∧
      t.mem = m ∧ t.regs 13 = word op.toNat ∧ ∀ j, j ≠ 13 → t.regs j = r j) := by
  have access : DataAccess p.readable (data + word i) 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by simp)⟩
  rv_block mapped
  rw [index.2.1, index.2.2.1]
  refine ⟨access, ?_⟩
  rw [view.opcode]
  refine ⟨_, .refl, ?_, rfl, rfl, ?_⟩
  · have test : word op.toNat = (0 : Word) ↔ op = 0 := byteEq op 0
    simp only [beq_iff_eq, test]
    rfl
  · intro j ne
    simp [put_apply, ne]

private theorem advanceZero (mapped : Text.Mapped base truthCode m)
    (ex : TextAccess p base truthCode.size) (index : Index r data n i)
    (lt : i < n) (bound : n < 2 ^ 31) :
    CheckedArrives p ⟨base + 618, r, m⟩ (fun t =>
      t.pc = (if i + 1 < n then base + 630 else base + 362) ∧ t.mem = m ∧
      Index t.regs data n (i + 1) ∧ ∀ j, j < 11 ∨ 15 < j → t.regs j = r j) := by
  obtain ⟨len, start, _, pos⟩ := index
  rv_block mapped
  rw [pos, len]
  have inc : word i + 1 = word (i + 1) := (BitVec.ofNat_add ..).symm
  have shift : word (i + 1) <<< 32 >>> 32 = word (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, word, BitVec.toNat_ofNat]
    omega
  rw [inc, extend_small (by omega), shift]
  refine ⟨_, .refl, ?_, rfl, ⟨len, start, rfl, rfl⟩, ?_⟩
  · simp only [decide_eq_true_eq, word, BitVec.toNat_ofNat]
    split_ifs <;> first | rfl | omega
  · intro j h
    simp [put_apply, show j ≠ 14 by omega, show j ≠ 15 by omega]

private theorem nonzero (mapped : Text.Mapped base truthCode m)
    (ex : TextAccess p base truthCode.size) (index : Index r data n i)
    (byte : r 13 = word op.toNat) (nz : op ≠ 0)
    (len : n = i + tail.length + 1) (bound : n < 2 ^ 31) :
    CheckedArrives p ⟨base + 640, r, m⟩ (Choice base r m (Script.castToBool (op :: tail))) := by
  obtain ⟨size, _, pos, _⟩ := index
  rv_block mapped
  rw [size, pos, len, word_pred]
  have test : word i = word (i + tail.length) ↔ tail = [] := by
    rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← List.length_eq_zero_iff]
    omega
  by_cases last : tail = []
  · rw [ite_eq_left (by simpa using test.mpr last)]
    rv_block mapped
    rw [byte]
    have sign : word op.toNat = (128 : Word) ↔ op = 128 := byteEq op 128
    by_cases neg : op = 128
    case' pos =>
      rw [ite_eq_right (by simpa using sign.mpr neg)]
      rv_block mapped
      subst op tail
      refine ⟨_, .refl, rfl, rfl, ?_⟩
    case' neg =>
      rw [ite_eq_left (by simpa using mt sign.mp neg)]
      subst tail
      refine ⟨_, .refl, ?_, rfl, ?_⟩
      · simp [Script.castToBool, nz, neg]
    all_goals
      intro j h
      simp [put_apply, show j ≠ 11 by omega, show j ≠ 15 by omega]
  · rw [ite_eq_right (by simpa using mt test.mp last)]
    refine ⟨_, .refl, ?_, rfl, ?_⟩
    · simp [Script.castToBool, nz, last]
    · intro j h
      simp [put_apply, show j ≠ 11 by omega]

/-- Starting with any nonempty suffix, the linked byte scan reaches
the continuation selected by castToBool. Every byte it reads belongs
to the supplied span, and the cursor advances on each zero. -/
theorem scanItem (mapped : Text.Mapped base truthCode m)
    (ex : TextAccess p base truthCode.size)
    (view : ScriptRange m (data + word i) stop (op :: tail))
    (read : Span p.readable (data + word i) (op :: tail).length)
    (index : Index r data n i) (len : n = i + tail.length + 1) (bound : n < 2 ^ 31) :
    CheckedArrives p ⟨base + 630, r, m⟩ (Choice base r m (Script.castToBool (op :: tail))) := by
  induction tail generalizing op i r
  all_goals
    obtain ⟨⟨pc, rs, heap⟩, start, dest, same, byte, held⟩ :=
      readItem mapped ex view read index
    dsimp only at dest same byte held
    subst heap
    have current : Index rs data n i := by
      simpa (disch := decide) only [Index, held] using index
    by_cases nz : op ≠ 0
    · rw [ite_eq_right nz] at dest
      subst pc
      obtain ⟨t, path, addr, mem, keep⟩ := nonzero mapped ex current byte nz len bound
      refine ⟨t, start.trans path, addr, mem, ?_⟩
      exact fun j h => (keep j h).trans (held j (by omega))
    have zero : op = 0 := by simpa using nz
    subst op
    rw [Script.castToBool_zero_cons]
    rw [ite_eq_left rfl] at dest
    subst pc
    obtain ⟨⟨addr, regs, out⟩, next, target, mem, idx, keep⟩ :=
      advanceZero mapped ex current (by omega) bound
    dsimp only at target mem idx keep
    subst out
    have saved (j : Nat) (h : j < 11 ∨ 15 < j) : regs j = r j :=
      (keep j h).trans (held j (by omega))
  · rw [ite_eq_right (by simp at len; omega)] at target
    exact ⟨_, start.trans next, target, rfl, saved⟩
  · rename_i head rest ih
    rw [ite_eq_left (by simp at len; omega)] at target
    subst addr
    have align : data + word (i + 1) = data + word i + word 1 := by
      rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
    have later : ScriptRange m (data + word (i + 1)) stop (head :: rest) := by
      rw [align]
      exact view.drop (k := 1) (by simp)
    have span : Span p.readable (data + word (i + 1)) (head :: rest).length := by
      rw [align]
      exact read.field 1 _ (by simp; omega)
    obtain ⟨t, path, result, memory, kept⟩ :=
      ih later span idx (by simp at len; omega)
    exact ⟨t, start.trans (next.trans path), result, memory,
      fun j h => (kept j h).trans (saved j h)⟩

variable {sp guard first last : Word} {regs : Nat → Word} {bytes : List UInt8}

/-- The first stack test after the second interpreter call selects
the script-false branch or the witness and P2SH checks. -/
def TopChoice (base sp guard : Word) (r regs : Nat → Word) (m : Memory)
    (value : Bool) (t : State) : Prop :=
  t.pc = (if value then base + 646 else base + 362) ∧ t.mem = m ∧
  Live r sp guard t.regs ∧ t.regs 21 = 1 ∧ t.regs 18 = regs 18 ∧ t.regs 26 = regs 26

private theorem takeChoice (mapped : Text.Mapped base truthCode m)
    (ex : TextAccess p base truthCode.size)
    (view : ScriptRange m (data + word 0) stop (op :: tail))
    (read : Span p.readable (data + word 0) (op :: tail).length)
    (bound : (op :: tail).length < 2 ^ 31)
    (index : Index regs data (op :: tail).length 0)
    (live : Live r sp guard regs) (success : regs 21 = 1)
    {initial : Nat → Word} (witness : regs 18 = initial 18) (stack : regs 26 = initial 26) :
    CheckedArrives p ⟨base + 630, regs, m⟩
      (TopChoice base sp guard r initial m (Script.castToBool (op :: tail))) := by
  obtain ⟨t, path, addr, mem, keep⟩ := scanItem mapped ex view read index (by simp) bound
  refine ⟨t, path, addr, mem, ?_, (keep 21 (by decide)).trans success,
    (keep 18 (by decide)).trans witness, (keep 26 (by decide)).trans stack⟩
  simpa (disch := decide) only [Live, keep] using live

/-- Given a nonempty stack and its last byte vector, VerifyScript
tests the full item. It takes the false branch exactly when Script's
castToBool is false. This includes the empty byte vector. -/
theorem topItem (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (ok : regs 10 = 1)
    (start : readLE m (sp + 56) 8 = first) (finish : readLE m (sp + 64) 8 = last)
    (occupied : first ≠ last)
    (beginRead : DataAccess p.readable (last + -24) 8)
    (endRead : DataAccess p.readable (last + -16) 8)
    (beginPtr : readLE m (last + -24) 8 = data) (endPtr : readLE m (last + -16) 8 = stop)
    (view : ScriptRange m data stop bytes) (read : Span p.readable data bytes.length)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩
      (TopChoice base sp guard r regs m (Script.castToBool bytes)) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [live.1, finish, start, ite_eq_right (by simpa using occupied)]
  iterate 2 refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [beginPtr, endPtr]
  refine ⟨beginRead, endRead, ?_⟩
  cases bytes with
  | nil =>
    rw [ite_eq_right (by simpa using view.empty.mpr rfl)]
    refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  | cons op tail =>
    have nonempty : stop ≠ data := fun h => List.cons_ne_nil _ _ (view.empty.mp h)
    rw [ite_eq_left (by simpa using nonempty), view.distance]
    have current : ScriptRange m (data + word 0) stop (op :: tail) := by
      rw [show data + word 0 = data from BitVec.add_zero _]
      exact view
    have span : Span p.readable (data + word 0) (op :: tail).length := by
      rw [show data + word 0 = data from BitVec.add_zero _]
      exact read
    apply takeChoice mapped ex current span view.bound
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
    all_goals rfl

/-- A single allocated stack element suffices for the top test, with
a readable payload that may even be empty. -/
theorem singleItem {fresh : Word} (mapped : Text.Mapped base truthCode m)
    (access : Span p.readable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (ok : regs 10 = 1)
    (stack : Output.Header m (sp + 56) fresh (fresh + 24) (fresh + 24))
    (element : Span p.readable fresh 24) (words : fresh.toNat % 8 = 0)
    (start : readLE m fresh 8 = data) (finish : readLE m (fresh + 8) 8 = stop)
    (view : ScriptRange m data stop bytes) (read : Span p.readable data bytes.length)
    (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩
      (TopChoice base sp guard r regs m (Script.castToBool bytes)) := by
  have last : readLE m (sp + 64) 8 = fresh + 24 := by
    have h := stack.2.1
    rw [BitVec.add_assoc] at h
    exact h
  have pos : fresh + 24 + -24 = fresh := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
  have next : fresh + 24 + -16 = fresh + 8 := by
    rw [BitVec.add_assoc]
    rfl
  refine topItem mapped access aligned live ok stack.1 last ?_ ?_ ?_
    (by rw [pos]; exact start) (by rw [next]; exact finish) view read ex
  · intro equal
    have h := congrArg (· - fresh) equal
    rw [BitVec.sub_self, BitVec.add_comm fresh, BitVec.add_sub_cancel] at h
    exact absurd h (by decide)
  · rw [pos]
    exact ⟨words, by simpa using element.field 0 8 (by decide)⟩
  · rw [next]
    exact Spend.rvSlot element words (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Verify

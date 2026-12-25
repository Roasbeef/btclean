import BtcLean.Impl.ISA.Spend.NumberBytes
import BtcLean.Impl.ISA.X86.BorrowMask
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The x86-64 number parser of btcd

  btcd's MakeScriptNum turns a stack item into a signed number. The caller
  gives the limit of four bytes. Consensus does not require the minimal
  encoding, so that test is off.

  Checked claims:
  * Every item of at most four bytes gives its Script number and no error.
  * The call writes only its frame and the slot of its first argument.
-/

namespace BtcLean.Impl.ISA.X86.ScriptNumber

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (append_byte sign_byte)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64MakeScriptNumBase

/-- The frame of the routine and its five argument slots. -/
abbrev layout : Layout := ⟨48, 40⟩

variable {p : Permissions} {H : GoHeap} {sp g src link : Word} {depth n i : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {bytes : List UInt8}

/-- The next index. -/
theorem succ_word (n : Nat) : word n + 1 = word (n + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- The routine opens its frame. The item has at most four bytes, and the
minimal encoding is not required. -/
theorem opens (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (run : Runs here (sp + word 48) g s) (len : s.regs 3 = word n) (few : n ≤ 4)
    (four : s.regs 6 = 4) (lax : (s.regs 7).truncate 8 = 0) (at_ : s.regs 0 = src) :
    CheckedArrives p s fun u => Runs (here + if n = 0 then 204 else 320) sp g u ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 u.mem ∧ u.regs 0 = src ∧
      u.regs 3 = word n ∧ (n ≠ 0 → u.regs 1 = 0 ∧ u.regs 2 = 0) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  go_spill user code h text 56 8
  have small : ¬4 < n := by omega
  go_step text run [at_, len, four]
  rw [ite_eq_right (by interval_cases n <;> decide)]
  go_step text run [lax]
  rw [ite_eq_left (by decide)]
  go_step text run [len]
  by_cases zero : n = 0
  · subst zero
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_,
      len, absurd rfl⟩
  rw [ite_eq_right (by interval_cases n <;> simp_all [word]), ite_eq_right zero]
  go_step text 320 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_, len,
    fun _ => ⟨rfl, rfl⟩⟩

/-- One turn of the loop adds one byte. -/
theorem round (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum))
    (run : Runs (here + 320) sp g s) (len : s.regs 3 = word n) (few : n ≤ 4) (more : i < n)
    (idx : s.regs 1 = word i) (at_ : s.regs 0 = src) {b acc : Word} (sum : s.regs 2 = acc)
    (allow : UserSpan p.readable (src + word i) 1) (byte : readLE s.mem (src + word i) 1 = b) :
    CheckedArrives p s fun u => Runs (here + 320) sp g u ∧ u.mem = s.mem ∧ u.regs 0 = src ∧
      u.regs 3 = word n ∧ u.regs 1 = word (i + 1) ∧ u.regs 2 = acc ||| b <<< (8 * i) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [at_, len, idx]
  rw [ite_eq_left (by interval_cases n <;> interval_cases i <;> decide)]
  go_step text 320 run [at_, len, idx, byte, sum]
  have ones (x : Word) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  refine ⟨allow, by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    rfl, at_, len, succ_word i, ?_⟩
  have small : i < 4 := by omega
  simp only [put]
  interval_cases i <;> simp [word, ones]

/-- After the last byte the sign is applied. -/
theorem close {last : BitVec 8} {acc : Word}
    (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 320) sp g s)
    (len : s.regs 3 = word (n + 1)) (few : n < 4) (idx : s.regs 1 = word (n + 1))
    (at_ : s.regs 0 = src) (sum : s.regs 2 = acc) (allow : UserSpan p.readable (src + word n) 1)
    (byte : readLE s.mem (src + word n) 1 = last.zeroExtend 64) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 3 = 0 ∧
      u.regs 0 = if (last.zeroExtend 64 : Word) &&& 128 = 0 then acc
        else -(acc &&& ~~~((128 : Word) <<< (8 * n))) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret := h.holds (48, 8, link) (.head _)
  dsimp only at ret
  have less : word (n + 1) + -1 = word n := word_pred (Nat.succ_pos n)
  have back : word (n + 1) + (src + -1) = src + word n := by
    rw [BitVec.add_comm src, ← BitVec.add_assoc, less, BitVec.add_comm]
  refine from_pc run.pc ?_
  go_step text run [at_, len, idx]
  rw [ite_eq_right (by simp)]
  go_step text run [at_, len, back, byte]
  refine ⟨allow, ?_⟩
  by_cases plain : (last.zeroExtend 64 : Word) &&& 128 = 0
  · rw [ite_eq_left (by simp only [beq_iff_eq]; clear byte; bv_decide), ite_eq_left plain]
    go_step text run [ret]
    exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, sum⟩
  rw [ite_eq_right (by simp only [beq_iff_eq]; clear byte; bv_decide), ite_eq_right plain]
  go_step text run [ret, len, sum, less]
  refine ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, ?_⟩
  interval_cases n <;> simp [word, BitVec.and_comm]

/-- An empty item is zero. -/
theorem empty (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 204) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧ u.regs 3 = 0 ∧
      u.regs 0 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- MakeScriptNum returns the value of an item of at most four bytes. -/
theorem number_run (enter : GoEnter p H depth 48 here btcdAMD64MakeScriptNum I start s)
    (code : Linked p I start (here, btcdAMD64MakeScriptNum)) (user : Canonical p)
    (deep : 48 ≤ depth) (item : Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) bytes.length)
    (stored : Stored (s.regs 0) bytes s.mem) (len : s.regs 3 = word bytes.length)
    (few : bytes.length ≤ 4) (four : s.regs 6 = 4) (lax : (s.regs 7).truncate 8 = 0) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = BitVec.ofInt 64 (decode bytes) ∧
      t.regs 3 = 0 ∧ GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] 0 s.mem t.mem := by
  obtain ⟨sp, down, run, b, finish⟩ := Stage.place (L := layout) (d := depth - 48) (rs := [])
    enter (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  have item := item.callee (k := 48) (d := depth - 48) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (show 96 ≤ 48 + 48 by decide)
  subst down
  refine arrives_bind (opens b.kept code user run len few four lax rfl)
    fun t ⟨run, k, t0, t3, regs⟩ => ?_
  have byte (i : Nat) (lt : i < bytes.length) {m : Memory} (same : m = t.mem) :
      UserSpan p.readable (s.regs 0 + word i) 1 ∧
        readLE m (s.regs 0 + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
    subst same
    refine ⟨(user.read item.1).field i 1 (by omega), ?_⟩
    rw [readByte, k.same item i lt, stored i lt]
  have done {u : State} (same : u.mem = t.mem)
      (h : Runs (readLE s.mem (s.regs 4) 8) (s.regs 4 - word layout.frame + word 56)
        (s.regs 14) u) : Back s u ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] 0 s.mem u.mem :=
    finish (l := [(48, 8, readLE s.mem (s.regs 4) 8)]) (same ▸ b.turn k) h
  by_cases none : bytes.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero none
    refine arrives_mono (empty k code user enter.canonical run) fun u ⟨run, mem, u3, u0⟩ => ?_
    have ⟨back, effect⟩ := done mem run
    exact ⟨back, u0, u3, effect⟩
  rw [ite_eq_right none] at run
  obtain ⟨t1, t2⟩ := regs none
  have loop (i : Nat) (le : i ≤ bytes.length) : CheckedArrives p t fun u =>
      Runs (here + 320) (s.regs 4 - word layout.frame) (s.regs 14) u ∧ u.mem = t.mem ∧
        u.regs 0 = s.regs 0 ∧ u.regs 3 = word bytes.length ∧ u.regs 1 = word i ∧
        u.regs 2 = word (littleEndianValue (bytes.take i)) := by
    induction i with
    | zero => exact ⟨run.pc ▸ by decide, t, .refl, run, rfl, t0, t3, t1, t2⟩
    | succ i ih =>
      refine arrives_bind (ih (by omega)) fun u ⟨run, mem, u0, u3, u1, u2⟩ => ?_
      have ⟨allow, value⟩ := byte i le mem
      refine arrives_mono (round (mem ▸ k) code run u3 few le u1 u0 u2 allow value)
        fun v ⟨run, mem', v0, v3, v1, v2⟩ => ⟨run, mem'.trans mem, v0, v3, v1, ?_⟩
      have small : (bytes.take i).length = i := by rw [List.length_take]; omega
      have step := append_byte (bytes.take i) bytes[i] (by omega)
      rw [small] at step
      rw [v2, step, List.take_append_getElem]
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero none
  rw [Nat.succ_eq_add_one] at size
  refine arrives_bind (loop _ le_rfl) fun u ⟨run, mem, u0, u3, u1, u2⟩ => ?_
  have ⟨allow, value⟩ := byte n (by omega) mem
  rw [size] at u3 u1
  refine arrives_mono (close (mem ▸ k) code user enter.canonical run u3 (by omega) u1 u0 u2 allow
    value) fun v ⟨run, mem', v3, v0⟩ => ?_
  have ⟨back, effect⟩ := done (mem'.trans mem) run
  refine ⟨back, ?_, v3, effect⟩
  have parts : bytes = bytes.take n ++ [bytes[n]] := by
    rw [List.take_append_getElem, ← size, List.take_length]
  have small : (bytes.take n).length = n := by rw [List.length_take]; omega
  have sign := sign_byte (bytes.take n) bytes[n] (by omega)
  rw [← parts, small] at sign
  rw [List.take_length] at v0
  exact v0.trans sign

end BtcLean.Impl.ISA.X86.ScriptNumber

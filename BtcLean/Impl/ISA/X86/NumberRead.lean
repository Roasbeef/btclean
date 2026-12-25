import BtcLean.Impl.ISA.ParsedNumber
import BtcLean.Impl.ISA.Spend.NumberWide
import BtcLean.Impl.ISA.X86.NumberReadCode

/-!
  # btcd's x86-64 number parser for every item

  This module joins the pieces of MakeScriptNum. The limit is four bytes for
  the numeric opcodes and five for the timelock opcodes.

  Checked claims:
  * An item within the limit gives its Script number and no error.
  * A longer item gives an error.
  * The parser changes its argument slots and nothing else that is in use.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.ParsedNumber (parsed_some parsed_none)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (append_byte_wide sign_byte_wide)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

namespace NumberRead

/-- The linked code of the parser and what its error needs. The allocator gets
`d` bytes of the stack. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The code of the parser. -/
  code : Linked p I start (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum)
  /-- Every permitted address is a user address. -/
  user : Canonical p
  /-- The code that converts an error. -/
  box : Linked p I start (btcdAMD64ConvTBase, btcdAMD64ConvT)
  /-- The library serves the conversion. -/
  boxes : Boxes p lib H d
  /-- The descriptor of the script error. -/
  type : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType)

end NumberRead

open NumberRead

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d limit : Nat} {I : Word → Prop}
  {start : Memory} {s : State} {bytes : List UInt8}

/-- MakeScriptNum reads an item with a limit of at most five bytes. -/
theorem makeNumber_run
    (enter : GoEnter p H depth 48 btcdAMD64MakeScriptNumBase btcdAMD64MakeScriptNum I start s)
    (needs : NumberRead.Needs p lib H d I start) (deep : 56 + d ≤ depth)
    (item : Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) bytes.length)
    (stored : ∀ i (h : i < bytes.length), s.mem (s.regs 0 + word i) = bytes[i].toBitVec)
    (len : s.regs 3 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (four : s.regs 6 = word limit) (most : limit ≤ 5) (lax : (s.regs 7).truncate 8 = 0)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ Parsed limit bytes (t.regs 0) (t.regs 3) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge 24) s.mem t.mem) s := by
  have code := needs.code
  have user := needs.user
  obtain ⟨sp, down, run, b, finish⟩ := Stage.place (L := layout) (d := depth - 48) (rs := [])
    enter (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  have item := item.callee (k := 48) (d := depth - 48) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (show 96 ≤ 48 + 48 by decide)
  subst down
  refine .block (opens b.kept code user run len small four most lax rfl)
    fun t ⟨run, k, t0, t3, regs⟩ => ?_
  have done {u : State} {l : Fields} {cost : Nat} (fee : cost ≤ H.charge 24)
      (k : Kept p H layout (s.regs 4 - word layout.frame) (s.regs 14) (depth - 48) I start s.mem l
        cost u.mem)
      (h : Runs (readLE s.mem (s.regs 4) 8) (s.regs 4 - word layout.frame + word 56)
        (s.regs 14) u) : Back s u ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge 24) s.mem u.mem := by
    have ⟨back, e⟩ := finish (b.turn k) h
    exact ⟨back, by simpa using e.weaken (by omega)⟩
  by_cases long : limit < bytes.length
  · rw [ite_eq_left long] at run
    refine .block (complain k code user (by omega) run) fun u ⟨m, ptr, k, at_, u0, u3⟩ => ?_
    have e16 := known% k 16 8 (word 19)
    have e24 := known% k 24 8 ptr
    have e32 := known% k 32 8 (word 53)
    have slot (off j : Nat) {a : Word} : a + word off + word j = a + word (off + j) := by
      rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
    refine k.box needs.boxes at_ needs.box (off := 16) (by omega) (by decide) needs.type u0 u3
      (by decide) (by decide) ⟨e16, (congrArg (readLE m · 8) (slot 16 8)).trans e24,
        (congrArg (readLE m · 8) (slot 16 16)).trans e32⟩ (by omega)
      (by simp [Segwit.Avoid, Layout.top]) (by decide) fun v run k _ => ?_
    refine .block (refuse (by simp) k code user enter.canonical run) fun w ⟨run, mem, w3⟩ =>
      .done ?_
    have ⟨back, e⟩ := done (by omega) (mem ▸ k) run
    exact ⟨back, parsed_none long (by rw [w3]; decide), e⟩
  rw [ite_eq_right long] at run
  have few : bytes.length ≤ 5 := by omega
  have byte (i : Nat) (lt : i < bytes.length) {m : Memory} (same : m = t.mem) :
      UserSpan p.readable (s.regs 0 + word i) 1 ∧
        readLE m (s.regs 0 + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
    subst same
    refine ⟨(user.read item.1).field i 1 (by omega), ?_⟩
    rw [readByte, k.same item i lt, stored i lt]
  by_cases none : bytes.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero none
    refine .block (empty k code user enter.canonical run) fun u ⟨run, mem, u3, u0⟩ => .done ?_
    have ⟨back, e⟩ := done (Nat.zero_le _) (mem ▸ k) run
    exact ⟨back, parsed_some (by omega) ⟨u0, u3⟩, e⟩
  rw [ite_eq_right none] at run
  obtain ⟨t1, t2⟩ := regs long none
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
      have step := append_byte_wide (bytes.take i) bytes[i] (by omega)
      rw [small] at step
      rw [v2, step, List.take_append_getElem]
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero none
  rw [Nat.succ_eq_add_one] at size
  refine .block (loop _ le_rfl) fun u ⟨run, mem, u0, u3, u1, u2⟩ => ?_
  have ⟨allow, value⟩ := byte n (by omega) mem
  rw [size] at u3 u1
  refine .block (close (mem ▸ k) code user enter.canonical run u3 (by omega) u1 u0 u2 allow
    value) fun v ⟨run, mem', v3, v0⟩ => .done ?_
  have ⟨back, e⟩ := done (Nat.zero_le _) (mem'.trans mem ▸ k) run
  refine ⟨back, parsed_some (by omega) ⟨?_, v3⟩, e⟩
  have parts : bytes = bytes.take n ++ [bytes[n]] := by
    rw [List.take_append_getElem, ← size, List.take_length]
  have small : (bytes.take n).length = n := by rw [List.length_take]; omega
  have sign := sign_byte_wide (bytes.take n) bytes[n] (by omega)
  rw [← parts, small] at sign
  rw [List.take_length] at v0
  exact v0.trans sign

end BtcLean.Impl.ISA.X86

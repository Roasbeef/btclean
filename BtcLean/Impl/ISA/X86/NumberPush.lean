import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.NewItem
import BtcLean.Impl.ISA.X86.NumberPushCode

/-!
  # The push of a number on x86-64

  Checked claims:
  * For every number whose magnitude is below 2^63 PushInt puts one new item on
    the stack. The item is the minimal encoding of the number.
  * The bytes of the item lie in a buffer that was free before.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

/-- The linked code behind PushInt, and the contracts of the runtime. The
allocator gets `d` bytes of the stack. -/
structure PushCode (p : Permissions) (lib : Library) (H : GoHeap) (d : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The addresses are canonical. -/
  user : Canonical p
  /-- The code of PushInt. -/
  push : Linked p I start (btcdAMD64PushIntBase, btcdAMD64PushInt)
  /-- The allocator of a slice. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The descriptor of the byte type. -/
  type : Constant p I start (GoElement.byte.base, GoElement.byte.image)
  /-- The write barrier is off. -/
  quiet : Quiet p I start
  /-- The runtime allocates slices. -/
  slices : Slices p lib H d

namespace NumberPush

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk main link v buf : Word}
  {depth d slots cost x i : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {l : Segwit.Fields} {s : State} {n : Int}

/-- The loop writes the first bytes of the magnitude. -/
theorem turns (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i))
    (run : Runs (here + 288) sp g s) (at_ : s.regs 0 = buf) (left : s.regs 6 = BitVec.ofNat 64 x)
    (idx : s.regs 1 = word 0) (size : s.regs 2 = word 9) (small : x < 2 ^ 63)
    (few : i ≤ (magnitudeBytes x).length) :
    CheckedArrives p s fun u => Runs (here + 288) sp g u ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 u.mem ∧ Digits buf x i u.mem ∧
      u.regs 0 = buf ∧ u.regs 6 = BitVec.ofNat 64 (x / 256 ^ i) ∧ u.regs 7 = s.regs 7 ∧
      u.regs 1 = word i ∧ u.regs 2 = word 9 := by
  induction i with
  | zero =>
    exact ⟨by rw [run.pc]; decide, s, .refl, run, h, own,
      fun j lt => absurd lt (Nat.not_lt_zero j), at_, by simpa using left, rfl, idx, size⟩
  | succ i ih =>
    refine arrives_bind (ih (by omega)) fun t ⟨run, h, own, digits, r0, r6, r7, r1, r2⟩ => ?_
    have eight := magnitude_few small
    refine arrives_mono (round h code user own free run r0 r6 ((rest_more small).mpr few) r1 r2
      (by omega)) fun u ⟨run, mem, h, u0, u6, u7, u1, u2⟩ => ?_
    have change : Changes [(buf, 9)] t.mem u.mem := by
      rw [mem]
      exact .store (List.mem_singleton_self _) (by omega) rfl _ _
    exact ⟨run, h, own.after (own.own (C := writerAssert) (rs := [(buf, 9)])
        (List.mem_singleton_self _) change).grown, mem ▸ digits.step rfl (by omega), u0,
      u6.trans (rest_step small), u7.trans r7, u1, u2⟩

/-- The routine fills its buffer with the encoding of the number. -/
theorem fills (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (128, 8, BitVec.ofInt 64 n) ∈ l) (mem' : (120, 8, stk) ∈ l)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i))
    (run : Runs (here + 55) sp g s) (at_ : s.regs 0 = buf) (some' : n ≠ 0)
    (small : n.natAbs < 2 ^ 63) :
    CheckedArrives p s fun u => Runs (here + 97) sp g u ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 u.mem ∧ Stored buf (encode n) u.mem ∧
      u.regs 0 = stk ∧ u.regs 1 = buf ∧ u.regs 2 = word (encode n).length ∧
      u.regs 3 = word 9 := by
  obtain ⟨i, len⟩ : ∃ i, (magnitudeBytes n.natAbs).length = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun none => by
      have := (magnitude_more n.natAbs 0).mpr (by simpa using some')
      omega
  have eight := magnitude_few small
  have sign : (BitVec.ofInt 64 n).toInt < 0 ↔ n < 0 := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  refine arrives_bind (begins h mem code user run) fun t ⟨run, same, r0, r6, r7, r1, r2⟩ => ?_
  rw [← same] at h own
  rw [magnitude_word small] at r6
  refine arrives_bind (turns h code user own free run (r0.trans at_) r6 r1 r2 small len.ge)
    fun u ⟨run, h, own, digits, u0, u6, u7, u1, u2⟩ => ?_
  have last : readLE u.mem (buf + word i) 1 =
      (BitVec.ofNat 8 (n.natAbs / 256 ^ i % 256)).zeroExtend 64 := by
    rw [digits.final]
    apply BitVec.eq_of_toNat_eq
    simp
  refine arrives_mono (signs h mem' code user own free run u0 (u6.trans (rest_done len.le)) u1 u2
    (by omega) (u7.trans r7) last) fun w ⟨run, h, w0, w1, w3, out⟩ => ?_
  have change : Changes [(buf, 9)] u.mem w.mem ∧ Stored buf (encode n) w.mem ∧
      w.regs 2 = word (encode n).length := by
    by_cases plain :
        ((BitVec.ofNat 8 (n.natAbs / 256 ^ i % 256)).zeroExtend 64 : Word) &&& 128 = 0
    · rw [ite_eq_left plain] at out
      obtain ⟨w2, mem⟩ := out
      have done := digits.signed len (by omega) (digits.final.symm.trans last).symm plain
      simp only [sign] at mem
      rw [w2, mem, done.2]
      refine ⟨?_, done.1, rfl⟩
      split
      · exact .store (List.mem_singleton_self _) (by omega) rfl _ _
      exact .refl
    rw [ite_eq_right plain] at out
    obtain ⟨w2, mem⟩ := out
    have done := digits.extended len (by omega) (digits.final.symm.trans last).symm plain
    simp only [sign] at mem
    rw [w2, mem, done.2]
    refine ⟨.store (List.mem_singleton_self _) (by omega) rfl _ _, done.1, rfl⟩
  exact ⟨run, h, own.after (own.own (C := writerAssert) (rs := [(buf, 9)])
    (List.mem_singleton_self _) change.1).grown, change.2.1, w0, w1, change.2.2, w3⟩

/-- PushInt pushes the encoding of a number. -/
theorem push_run (enter : GoEnter p H depth 24 here btcdAMD64PushInt I start s)
    (needs : PushCode p lib H d I start) (deep : 120 + d ≤ depth) (at_ : s.regs 0 = stk)
    (arg : s.regs 3 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (free : xs.length < slots)
    (room : H.charge 9 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      PushOutcome p H stk main slots xs (encode n) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) (ranges stk main slots ++ [(s.regs 4 + 8, 16)])
        (H.charge 9) s.mem t.mem) s := by
  have user := needs.user
  have code := needs.push
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 112) enter
    (show 112 + (depth - 112) ≤ depth by omega) (by decide) owned holds
  have ends {x : Item} {cost : Nat} {l : Segwit.Fields} {u : State} (le : cost ≤ H.charge 9)
      (b' : StackStage p H layout (ranges stk main slots) (s.regs 4 - word 112) (s.regs 14)
        (depth - 112) I start s.mem stk main slots l cost xs u.mem)
      (l1 : (120, 8, stk) ∈ l) (l2 : (112, 8, readLE s.mem (s.regs 4) 8) ∈ l)
      (run : Runs (here + 97) (s.regs 4 - word 112) (s.regs 14) u)
      (r0 : u.regs 0 = stk) (r1 : u.regs 1 = x.ptr) (r2 : u.regs 2 = word x.bytes.length)
      (r3 : u.regs 3 = word x.cap) (bytes : x.bytes = encode n) (new : NewItem p H x s.mem u.mem) :
      Served p lib (fun t => Back s t ∧
        PushOutcome p H stk main slots xs (encode n) s.mem t.mem ∧
        GoEffect p writerAssert H (s.regs 4) (ranges stk main slots ++ [(s.regs 4 + 8, 16)])
          (H.charge 9) s.mem t.mem) u := by
    refine .block (finish ((b'.forget (List.forall_mem_cons.mpr ⟨l1, List.forall_mem_singleton.mpr
      l2⟩)).rebase) code user needs.quiet enter.canonical run r0 r1 r2 r3 free)
      fun t ⟨run, c⟩ => .done ?_
    have ⟨back, e⟩ := close (b'.stage.join c.stage) run
    exact ⟨back, ⟨x, bytes, new.after b c.stage.effect, c.holds⟩, by simpa using e.weaken le⟩
  by_cases none : n = 0
  · subst none
    refine .block (zero b.stage.kept code user run at_ arg) fun u ⟨run, k, u0, u1, u2, u3⟩ => ?_
    exact ends (x := ⟨0, 0, []⟩) (Nat.zero_le _) (b.turn k) (.head _) (.tail _ (.head _)) run u0 u1
      u2 u3 (by simp) (.empty _ _)
  have some' : BitVec.ofInt 64 n ≠ 0 := fun zero => none (by
    have := congrArg BitVec.toInt zero
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
    simpa using this)
  refine .block (asks b.stage.kept code user (by omega) run at_ arg some')
    fun u ⟨m, k, at1, u0, u3, u1⟩ => ?_
  refine k.slice (k := .byte) (len := 0) (cap := 9) needs.slices at1 needs.make (by omega)
    (by decide) needs.type u0 u3 u1 (by decide) (by decide)
    (by simpa [GoElement.width] using room) (of_decide_eq_true rfl) (by decide)
    fun t run k own fresh => ?_
  simp only [GoElement.width, Nat.one_mul, Nat.zero_add] at k own fresh
  refine .block (fills k (.head _) (.tail _ (.head _)) code user own fresh.free run rfl none small)
    fun w ⟨run, k, own, stored, w0, w1, w2, w3⟩ => ?_
  have short := encode_few small
  exact ends (x := ⟨t.regs 0, 9, encode n⟩) (Nat.zero_add _).le (b.turn k) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) run w0 w1 w2 w3 rfl
    (.buffer own fresh.free stored (by omega) (by omega) (by decide))

end NumberPush

end BtcLean.Impl.ISA.X86

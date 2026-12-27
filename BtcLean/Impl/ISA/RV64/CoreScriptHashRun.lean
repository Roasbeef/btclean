import BtcLean.Impl.ISA.RV64.CoreEvalRunnable
import BtcLean.Impl.ISA.RV64.CoreScriptHashEnterCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashSpend
import BtcLean.Impl.ISA.RV64.CoreScriptHashState

/-!
  # The EvalScript calls of VerifyScript on RV64

  VerifyScript calls EvalScript for the unlocking script, the locking script
  and the redeem script. The three calls differ only in the script and in
  the place of the execution data.

  Checked claims:
  * Each call has the result of the reference interpreter on the present
    stack and keeps the copy of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval
open BtcLean.Script (CheckContext)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' table tx cache obj data ret x : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' need : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {code : List UInt8}

/-- The parameters of a call with the script `code` and execution data at
the slot `x`. -/
def VerifyCall.eval (R : VerifyCall) (g : Nat → Word) (ret : Word)
    (blocks : List (Word × Nat)) (obj data : Word) (code : List UInt8) (x : Word) : EvalCall where
  sp := R.sp + 18446744073709549872#64
  g := g
  back := ret
  guard := R.guard
  vec := R.sp + 56#64
  blocks := (R.sp + x, 40) :: blocks
  script := obj
  data := data
  code := code
  flags := R.flags
  checker := R.checker
  version := 0
  err := R.err
  exec := R.sp + x
  cursor := data

/-- The slots that the call may change. -/
def evalSlots (x : Word) : List (Word × Nat) :=
  [(18446744073709484096#64, 67520), (56#64, 24), (x, 40)]

/-- The low end of the callee's frame. -/
private theorem low_end (sp : Word) : sp + 18446744073709549872#64 - BitVec.ofNat 64 65776 =
    sp + 18446744073709484096#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- All that the call may change. -/
theorem eval_ranges {g : Nat → Word} {blocks : List (Word × Nat)} :
    (R.eval g ret blocks obj data code x).ranges =
      (R.sp + 18446744073709484096#64, 67520) :: (R.sp + 56#64, 24) :: (R.err, 4) ::
        (R.sp + x, 40) :: blocks := by
  change (R.sp + 18446744073709549872#64 - BitVec.ofNat 64 65776, _) :: _ = _
  rw [low_end]
  rfl

/-- Each of these ranges is a slot, the status word or a block. -/
private theorem eval_range {g : Nat → Word} {blocks : List (Word × Nat)} {r : Word × Nat}
    (mem : r ∈ (R.eval g ret blocks obj data code x).ranges) :
    r ∈ spots R.sp (evalSlots x) ∨ r = (R.err, 4) ∨ r ∈ blocks := by
  rw [eval_ranges] at mem
  simp only [List.mem_cons] at mem
  simp only [evalSlots, spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false]
  rcases mem with h | h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inl (.inr (.inr h))
  · exact .inr (.inr h)

/-- The range of the callee's frame. -/
private theorem range_eq {g : Nat → Word} {blocks : List (Word × Nat)} :
    (R.eval g ret blocks obj data code x).range = (R.sp + 18446744073709484096#64, 67520) := by
  change (R.sp + 18446744073709549872#64 - BitVec.ofNat 64 65776, _) = _
  rw [low_end]

/-- The call of EvalScript with the state of VerifyScript around it. -/
theorem runScript {limit : Nat} (services : Services p H lib S base encode pair)
    (fixed : VerifyFixed p H lib S base start R)
    (spend : VerifySpend p H lib S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + need) u.mem vals out cap rows out' cap'
      rows' temp)
    (pc : u.pc = evalEntry) (top : u.regs 2 = R.sp) (link : u.regs 1 = ret)
    (args : Regs (callRegs R obj (R.sp + x)) u.regs) (even : ret.toNat % 2 = 0)
    (place : x = 216#64 ∨ x = 344#64 ∨ x = 472#64)
    (input : ScriptInput p H u.mem (R.eval u.regs ret (stackBlocks out cap rows) obj data code
      x).ranges obj data code limit)
    (runs : Runnable (Throws p H lib S base) .base flags ctx need code (stackItems rows))
    (few : rows.length ≤ 1000) (plain : R.flags &&& 64#64 = 0)
    (away : ∀ o ∈ evalSlots x, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (fit : ∀ o ∈ cellSlots vals, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
    (next : ∀ v new cap1 rows1, CallSite R.sp u.regs ret v →
      v.regs 10 = verdictWord (Script.eval flags .base (ctx.spendChecker.signatureChecker none none)
        0 code
        (stackItems rows)) →
      readLE v.mem R.err 4 = statusOf (Script.eval flags .base
        (ctx.spendChecker.signatureChecker none none) 0
        code (stackItems rows)) →
      (∀ stack, Script.eval flags .base (ctx.spendChecker.signatureChecker none none) 0 code
        (stackItems rows) = .ok stack → stackItems rows1 = stack) →
      H.Keeps (R.eval u.regs ret (stackBlocks out cap rows) obj data code x).ranges u.mem v.mem →
      VerifyStage H S base start R mine k v.mem vals new cap1 rows1 out' cap' rows' temp →
      Served p lib post v)
    (bounded : limit + 29 < 2 ^ 31 := by decide) : Served p lib post u := by
  obtain ⟨p1, p2, p3⟩ : (x + 68496#64).toNat + 40 ≤ 69216 ∧
      SlotsApart (18446744073709484096#64, 67520) (x, 40) ∧ SlotsApart (x, 40) (56#64, 24) := by
    rcases place with rfl | rfl | rfl <;> decide
  have copyGap : ∀ o ∈ evalSlots x, ∀ z ∈ [((80#64 : Word), 24)], SlotsApart o z := by
    rcases place with rfl | rfl | rfl <;> decide
  have slotFit : ∀ o ∈ evalSlots x, (o.1 + 68496#64).toNat + o.2 ≤ 69216 := by
    rcases place with rfl | rfl | rfl <;> decide
  have frame : StackFrame S 65776 1744 (R.sp + 18446744073709549872#64) :=
    fixed.frame.callee (inner := R.sp + 18446744073709549872#64) (taken := 1744) (low := 65776)
      (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide)
      (by decide)
  have back : R.sp + 18446744073709549872#64 + 1744#64 = R.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have room := fixed.frame.room fixed.ses
  simp only [Regs, callRegs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at args
  obtain ⟨a10, a11, a12, a13, a14, a15, a16⟩ := args
  have errRange (z : Word) (n : Nat) (fit : (z + 68496#64).toNat + n ≤ 69216) :
      Apart (R.sp + z, n) (R.err, 4) := fixed.errApart.mono (R.slot z n fit)
  have own := h.work.apart
  refine evalRunnable (E := R.eval u.regs ret (stackBlocks out cap rows) obj data code x)
    (mine := stackBlocks out' cap' rows' ++ (temp ++ mine)) (k := k) (need := need)
    (exec := R.sp + x) services
    { ses := fixed.ses
      linked := fixed.linked
      frame := frame
      guard := fixed.guard
      even := even
      inside := fixed.slot 56#64 24 (by decide)
      apart := by
        rw [range_eq]
        exact (show SlotsApart (18446744073709484096#64, 67520) (56#64, 24) by decide).spots
      errInside := fixed.errInside
      errApart := by
        rw [range_eq]
        exact errRange 18446744073709484096#64 67520 (by decide)
      errVec := errRange 56#64 24 (by decide)
      errSome := fixed.errSome
      object := input.script.object
      vecEven := room.even 56#64 8 (by decide)
      errEven := fixed.errEven
      objectEven := input.script.even
      objectRead := input.script.objectRead
      objectOwned := input.objectOwned
      objectClear := input.objectClear
      read := input.script.read
      owned := input.owned
      clear := input.clear
      bytes := input.script.bytes
      sized := (Nat.add_le_add_right input.script.small 29).trans_lt bounded
      third := fixed.third
      span := fixed.span
      most := fixed.most }
    (spend.eval rfl rfl rfl)
    { pc := pc
      link := link
      top := top.trans back.symm
      saved := fun _ _ => rfl
      vecArg := a10
      scriptArg := a11
      flagsArg := a12
      checkerArg := a13
      versionArg := a14
      execArg := a15
      execAt := rfl
      errArg := a16
      execEven := room.even x 8 (by rcases place with rfl | rfl | rfl <;> decide)
      plain := plain
      versions := .inl rfl
      execInside := fixed.slot x 40 p1
      execApart := by
        rw [range_eq]
        exact p2.spots
      execVec := p3.spots
      cursor := rfl
      blocks := fun _ mem => mem
      stack := h.stack
      even := h.even
      short := h.short
      work := by
        rw [wide_zero (few.trans (by decide)), Nat.add_zero]
        simpa only [verifyBlocks, List.append_assoc] using h.work } runs
    (few.trans (by decide)) ?_
  intro v new cap1 rows1 done
  obtain ⟨names, trail, listed⟩ := done.trail
  have bound {r : Word × Nat}
      (mem : r ∈ (R.eval u.regs ret (stackBlocks out cap rows) obj data code x).ranges) :
      Part r S ∨ r ∈ stackBlocks out cap rows := by
    rcases eval_range mem with mem | rfl | mem
    · exact .inl ((R.slots slotFit r mem).trans fixed.frame.inside)
    · exact .inl fixed.errInside
    · exact .inr mem
  have miss {os : List (Word × Nat)} (gap : ∀ o ∈ evalSlots x, ∀ z ∈ os, SlotsApart o z)
      (fits : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
      ∀ r ∈ (R.eval u.regs ret (stackBlocks out cap rows) obj data code x).ranges,
        ∀ q ∈ spots R.sp os, Apart r q := by
    intro r mem q mem'
    rcases eval_range mem with mem | rfl | mem
    · exact spots_apart gap r mem q mem'
    · exact fixed.errSlots fits _ (List.mem_singleton_self _) q mem'
    · exact (h.away ((R.slots fits q mem').trans fixed.frame.inside) r
        (List.mem_append_left _ mem)).symm
  have inS {os : List (Word × Nat)} (fits : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) :
      ∀ q ∈ spots R.sp os, H.Owned u.mem q.1 q.2 := fun q mem =>
    h.work.owned ⟨S, List.mem_cons_self, (R.slots fits q mem).trans fixed.frame.inside⟩
  have blocksApart : ∀ r ∈ stackBlocks out cap rows, ∀ b ∈ stackBlocks out' cap' rows',
      Apart r b := by
    have pairs := own
    simp only [verifyBlocks, List.append_assoc] at pairs
    exact fun r mem b mem' => (List.pairwise_append.mp pairs).2.2 r mem b
      (List.mem_append_left _ mem')
  have site : CallSite R.sp u.regs ret v := by
    have := done.site
    rwa [show (R.eval u.regs ret (stackBlocks out cap rows) obj data code x).sp + 1744#64 =
      R.sp from back] at this
  refine next v new cap1 rows1 site done.value done.status done.items trail.keeps
    { cells := h.cells.keeps trail.keeps (inS fit) (miss away fit)
      stack := done.stack
      copy := h.copy.keeps trail.keeps
        (inS (os := [(80#64, 24)]) (by decide) _ (List.mem_singleton_self _))
        (fun b mem => Heap.block_owned (h.work.live b (List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_left _ mem)))))
        (fun r mem => miss (os := [(80#64, 24)]) copyGap (by decide) r mem _
          (List.mem_singleton_self _)) fun r mem b mem' => ?_
      even := done.even
      copyEven := h.copyEven
      short := done.short
      copyShort := h.copyShort
      work := by simpa only [verifyBlocks, List.append_assoc] using done.work
      trail := ?_ }
  · rcases bound mem with part | mem
    · exact h.away part b (List.mem_append_right _ (List.mem_append_left _ mem'))
    · exact blocksApart r mem b mem'
  · obtain ⟨old, first, own'⟩ := h.trail
    refine ⟨names ++ old, first.trans trail fun q mem => ?_, fun b mem => ?_⟩
    · rcases eval_range mem with mem | rfl | mem
      · exact ⟨R.range, by simp [VerifyCall.ranges], R.slots slotFit q mem⟩
      · exact ⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩
      · exact ⟨q, List.mem_append_right _ (own' q (List.mem_append_left _ mem)), .refl⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (listed b mem)
      · exact List.mem_append_right _ (own' b (List.mem_append_right _ mem))

end BtcLean.Impl.ISA.RV64.CoreScriptHash

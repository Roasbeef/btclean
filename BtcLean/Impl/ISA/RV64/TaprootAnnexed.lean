import BtcLean.Impl.ISA.BufferNew
import BtcLean.Impl.ISA.RV64.AnnexCalls
import BtcLean.Impl.ISA.RV64.BufferBytes

/-!
  # The hash of the annex in the btcd BIP341 signature hash on RV64

  The key path and the script path have one closure each for the annex. Both
  closures have the same instructions. They serialize the annex to a buffer and
  hash the bytes.

  Checked claims:
  * Each closure gets the hash of its annex from HashB.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The closure of the script path or of the key path. -/
def annexed (script : Bool) : Word × Array (BitVec 8) :=
  if script then (btcdRV64ScriptPathWithAnnexBase, btcdRV64ScriptPathWithAnnex)
  else (btcdRV64KeyPathWithAnnexBase, btcdRV64KeyPathWithAnnex)

/-- The parts of the stack that the closure may change. -/
def annexArea : List (Nat × Nat) := [(0, 88), (96, 16)]

/-- The words that the closure saves. -/
abbrev annexFields (link q ptr len cap : Word) : Fields :=
  [(64, 8, cap), (56, 8, len), (72, 8, ptr), (96, 8, q), (0, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g q c link ptr len cap o : Word}
  {D depth e fee cost size most : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop} {script : Bool} {msg : List UInt8}

/-- A constant at a fixed distance from the code. -/
local macro "near_code" : tactic =>
  `(tactic| first
    | (change btcdRV64KeyPathWithAnnexBase + _ = _; decide)
    | (change btcdRV64ScriptPathWithAnnexBase + _ = _; decide))

/-- The prologue saves the arguments and asks for a buffer. -/
theorem annexEnter (code : Linked p I start (annexed script))
    (h : GoLocals writerAssert p H ⟨S, D, 24⟩ g I start start [(8, 16)] [] 0 s.mem)
    (deep : 88 ≤ D) (pc : s.pc = (annexed script).1) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (arg : s.regs 10 = q) (at_ : s.regs 26 = c) (align : c.toNat % 8 = 0)
    (span : Span (fun x => p.readable x ∧ I x) c 32) :
    CheckedArrives p s fun u =>
      ReadyIn 112 annexArea p H (S - word 88) g (D - 88) I start start
        btcdRV64NewObjectTrampolineBase (annexFields link q (readLE start (c + 8) 8)
          (readLE start (c + 16) 8) (readLE start (c + 24) 8)) 0 u ∧
        u.regs 1 = (annexed script).1 + 62 ∧ u.regs 10 = GoType.buffer.base := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  have seat : GoLocals writerAssert p H ⟨S - word 88, D - 88, 112⟩ g I start start annexArea [] 0
      s.mem := h.deeper (k := 88) deep rfl
  have base : S + -88 = S - word 88 := (BitVec.sub_eq_add_neg _ _).symm
  have putBase {pc w : Word} {r : Nat → Word} {m : Memory} {post : State → Prop}
      (h : GoLocals writerAssert p H ⟨S - word 88, D - 88, 112⟩ g I start start annexArea [] 0 m)
      (run : ∀ q, GoLocals writerAssert p H ⟨S - word 88, D - 88, 112⟩ g I start start annexArea
        [(0, 8, w)] 0 q → Text.Mapped (annexed script).1 (annexed script).2 q →
          CheckedArrives p ⟨pc, r, q⟩ post) :
      DataAccess p.writable (S - word 88) 8 ∧
        CheckedArrives p ⟨pc, r, storeLE 8 m (S - word 88) w⟩ post := by
    have done := put (w := w) h code 0 8 (List.forall_mem_nil _) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) run
    rwa [show S - word 88 + word 0 = S - word 88 from BitVec.add_zero _] at done
  have f8 := field span align 8 8 (by decide) (.inr rfl) rfl
  have f16 := field span align 16 8 (by decide) (.inr rfl) rfl
  have f24 := field span align 24 8 (by decide) (.inr rfl) rfl
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex putBase ⊢
    rv_window text ex
    simp only [stack, thread]
    rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
    refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
    rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
    rv_window text ex
    simp only [stack, ret, base]
    refine putBase seat fun m0 seat text => ?_
    rv_window text ex
    simp only [stack, ret, base]
    refine putBase (seat.forget (List.forall_mem_nil _)) fun m1 seat text => ?_
    rv_window text ex
    simp only [arg]
    refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
    rv_window text ex
    simp only [at_, show readLE m2 (c + 8) 8 = _ from seat.frame.read f8.2]
    refine ⟨f8.1, put seat code 72 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_⟩
    rv_window text ex
    simp only [at_, show readLE m3 (c + 16) 8 = _ from seat.frame.read f16.2]
    refine ⟨f16.1, put seat code 56 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_⟩
    rv_window text ex
    simp only [at_, show readLE m4 (c + 24) 8 = _ from seat.frame.read f24.2]
    refine ⟨f24.1, put seat code 64 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_⟩
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, rfl, by near_code⟩

/-- The registers of the call of WriteVarBytes. -/
theorem annexWrite (h : StageIn 112 annexArea p H sp g depth I start o ((annexed script).1 + 62)
      (annexFields link q ptr len cap) cost size msg s) (code : Linked p I start (annexed script))
    (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o btcdRV64WriteVarBytesBase
        ((80, 8, o) :: annexFields link q ptr len cap) cost size msg u ∧
        u.regs 1 = (annexed script).1 + 86 ∧ u.regs 10 = btcdRV64WriterITabBase ∧ u.regs 11 = o ∧
        u.regs 12 = 0 ∧ u.regs 13 = ptr ∧ u.regs 14 = len ∧ u.regs 15 = cap := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex code ⊢
    rv_window text ex
    simp only [h.stack, arg]
    refine keep h.seat code 80 8 (of_decide_eq_true rfl) (by decide) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    have ptrAt : readLE m0 (sp + 72) 8 = ptr := seat.locals.holds (72, 8, _) (by field_mem)
    have lenAt : readLE m0 (sp + 56) 8 = len := seat.locals.holds (56, 8, _) (by field_mem)
    have capAt : readLE m0 (sp + 64) 8 = cap := seat.locals.holds (64, 8, _) (by field_mem)
    rv_window text ex
    simp only [h.stack, ptrAt, lenAt, capAt]
    exact ⟨load seat (by decide), load seat (by decide), load seat (by decide), _, .refl,
      ⟨by dsimp only; decide, h.stack, h.thread, seat, h.short⟩, rfl, by near_code, arg, rfl,
      rfl, rfl, rfl⟩

/-- The closure asks for the bytes of the buffer. -/
theorem annexBytes (h : StageIn 112 annexArea p H sp g depth I start o ((annexed script).1 + 86)
      ((80, 8, o) :: annexFields link q ptr len cap) cost size msg s)
    (code : Linked p I start (annexed script)) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o btcdRV64BufferBytesTrampolineBase
        (annexFields link q ptr len cap) cost size msg u ∧
        u.regs 1 = (annexed script).1 + 92 ∧ u.regs 10 = o := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  have cell : readLE s.mem (sp + 80) 8 = o := h.know (80, 8, _) (by field_mem)
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex ⊢
    rv_window text ex
    simp only [h.stack, cell]
    exact ⟨h.get (by decide), _, .refl, ⟨by dsimp only; decide, h.stack, h.thread,
      h.seat.forget fun _ => .tail _, h.short⟩, rfl, rfl⟩

/-- The closure calls HashB with the registers that Bytes returned. -/
theorem annexHash (h : StageIn 112 annexArea p H sp g depth I start o ((annexed script).1 + 92)
      (annexFields link q ptr len cap) cost size msg s)
    (code : Linked p I start (annexed script)) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o btcdRV64HashBBase
        (annexFields link q ptr len cap) cost size msg u ∧
        u.regs 1 = (annexed script).1 + 96 ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = s.regs 11 ∧
        u.regs 12 = s.regs 12 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex ⊢
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, h.seat, h.short⟩, rfl, rfl, rfl,
      rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Taproot

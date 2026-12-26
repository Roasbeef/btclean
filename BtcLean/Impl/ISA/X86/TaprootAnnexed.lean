import BtcLean.Impl.ISA.BufferNew
import BtcLean.Impl.ISA.X86.AnnexCalls
import BtcLean.Impl.ISA.X86.BufferBytes
import BtcLean.Impl.ISA.X86.BufferRuns
import BtcLean.Impl.ISA.X86.ExecuteEntry

/-!
  # The hash of the annex in the btcd BIP341 signature hash on x86-64

  The key path and the script path have one closure each for the annex. Both
  closures have the same instructions. They serialize the annex to a buffer and
  hash the bytes.

  Checked claims:
  * Each closure gets the hash of its annex from HashB.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The closure of the script path or of the key path. -/
def annexed (script : Bool) : Word × Array (BitVec 8) :=
  if script then (btcdAMD64ScriptPathWithAnnexBase, btcdAMD64ScriptPathWithAnnex)
  else (btcdAMD64KeyPathWithAnnexBase, btcdAMD64KeyPathWithAnnex)

/-- The parts of the stack that the closure may change. The return address lies
in the first part, and it is one of the known words. -/
def annexArea : List (Nat × Nat) := [(0, 96), (96, 16)]

/-- The words that the closure saves, and its return address. -/
abbrev annexFields (link q ptr len cap : Word) : Fields :=
  [(56, 8, cap), (48, 8, len), (64, 8, ptr), (96, 8, q), (88, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g q c link ptr len cap o : Word}
  {D depth e fee cost size most : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {post : State → Prop} {script : Bool} {msg : List UInt8}

/-- A constant at a fixed distance from the code. -/
local macro "near_code" : tactic =>
  `(tactic| first
    | (change btcdAMD64KeyPathWithAnnexBase + _ = _; decide)
    | (change btcdAMD64ScriptPathWithAnnexBase + _ = _; decide))

/-- The prologue saves the arguments and asks for a buffer. -/
theorem annexEnter (user : Canonical p) (code : Linked p I start (annexed script))
    (h : GoLocals writerAssert p H ⟨S, D, 16⟩ g I start start [(0, 16)] [] 0 s.mem)
    (deep : 104 ≤ D) (call : Calls (annexed script).1 link S g s) (arg : s.regs 0 = q)
    (at_ : s.regs 2 = c) (span : Span (fun x => p.readable x ∧ I x) c 32) :
    CheckedArrives p s fun u =>
      ReadyIn 112 annexArea p H (S - word 96) g (D - 96) I start start
        (Calls btcdAMD64NewObjectBase ((annexed script).1 + 62) (S - word 96) g)
        (annexFields link q (readLE start (c + 8) 8) (readLE start (c + 16) 8)
          (readLE start (c + 24) 8)) 0 u ∧ u.regs 0 = GoType.buffer.base := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have linkAt : S - 8 = S - word 96 + word 88 := by simp only [word]; bv_decide
  have bp : S - 8 - 8 = S - word 96 + word 80 := by simp only [word]; bv_decide
  have base : S - word 96 + word 80 - 80 = S - word 96 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 96, D - 96, 112⟩ g I start start annexArea [] 0
      s.mem := h.deeper (k := 96) (by dsimp only; omega) rfl
  have low : GoLocals writerAssert p H ⟨S - word 96, D - 96, 112⟩ g I start start annexArea
      [(88, 8, link)] 0 s.mem :=
    { low with
      holds := fun f mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact linkAt ▸ call.link
      inside := fun f mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact (by decide : 88 + 8 ≤ 112) }
  have f8 := field user span 8 8 (by decide)
  have f16 := field user span 16 8 (by decide)
  have f24 := field user span 24 8 (by decide)
  have some' : 8 ≤ D - 96 := by omega
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex code ⊢
    x86_block text
    simp only [zeroAdd, run.stack, run.thread]
    rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
    refine ⟨user.read guard.2.1, ?_⟩
    erw [ite_eq_right (Execute.above (by rw [less]; omega))]
    x86_block text
    simp only [run.stack, bp]
    refine put user low code 80 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    have seat := seat.forget (l' := [(88, 8, link)]) fun _ => .tail _
    x86_block text
    simp only [zeroAdd, base, arg]
    refine put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    x86_block text
    simp only [zeroAdd, at_, show readLE m1 (c + 8) 8 = _ from seat.frame.read f8.2]
    refine ⟨f8.1, put user seat code 64 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
    x86_block text
    simp only [zeroAdd, at_, show readLE m2 (c + 16) 8 = _ from seat.frame.read f16.2]
    refine ⟨f16.1, put user seat code 48 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_⟩
    x86_block text
    simp only [zeroAdd, at_, show readLE m3 (c + 24) 8 = _ from seat.frame.read f24.2]
    refine ⟨f24.1, put user seat code 56 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_⟩
    x86_block text
    exact ⟨below user seat.frame some', by dsimp only; decide, _, .refl,
      ⟨.of (m := m4) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
        congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact seat.called some'⟩,
      by near_code⟩

/-- The registers of the call of WriteVarBytes. -/
theorem annexWrite (user : Canonical p) (h : StageIn 112 annexArea p H sp g depth I start o
      (Runs ((annexed script).1 + 62) sp g) (annexFields link q ptr len cap) cost size msg s)
    (code : Linked p I start (annexed script)) (deep : 8 ≤ depth) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o
        (Calls btcdAMD64WriteVarBytesBase ((annexed script).1 + 101) sp g)
        ((72, 8, o) :: annexFields link q ptr len cap) cost size msg u ∧
        u.regs 0 = btcdAMD64WriterITabBase ∧ u.regs 3 = o ∧ u.regs 1 = 0 ∧ u.regs 7 = ptr ∧
        u.regs 6 = len ∧ u.regs 8 = cap := by
  refine from_pc h.run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  have run := h.run
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex code ⊢
    x86_block text
    simp only [zeroAdd, run.stack, arg]
    refine keep user h.seat code 72 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
    have ptrAt : readLE m0 (sp + 64) 8 = ptr := seat.locals.holds (64, 8, _) (by field_mem)
    have lenAt : readLE m0 (sp + 48) 8 = len := seat.locals.holds (48, 8, _) (by field_mem)
    have capAt : readLE m0 (sp + 56) 8 = cap := seat.locals.holds (56, 8, _) (by field_mem)
    x86_block text
    simp only [zeroAdd, run.stack, arg, ptrAt, lenAt, capAt]
    exact ⟨load user seat (by decide), load user seat (by decide), load user seat (by decide),
      below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
      asks seat deep h.short (enters% run) (by decide), by near_code, rfl, rfl, rfl, rfl, rfl⟩

/-- The closure asks for the bytes of the buffer. -/
theorem annexBytes (user : Canonical p) (h : StageIn 112 annexArea p H sp g depth I start o
      (Runs ((annexed script).1 + 101) sp g) ((72, 8, o) :: annexFields link q ptr len cap) cost
      size msg s) (code : Linked p I start (annexed script)) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o
        (Calls btcdAMD64BufferBytesBase ((annexed script).1 + 111) sp g)
        (annexFields link q ptr len cap) cost size msg u ∧ u.regs 0 = o := by
  refine from_pc h.run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  have run := h.run
  have cell : readLE s.mem (sp + 72) 8 = o := h.know (72, 8, _) (by field_mem)
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex ⊢
    x86_block text
    simp only [zeroAdd, run.stack, cell]
    exact ⟨h.get user (by decide), below user h.seat.locals.frame deep, by dsimp only; decide, _,
      .refl, asks (h.seat.forget fun _ => .tail _) deep h.short (enters% run) (by decide), rfl⟩

/-- The closure calls HashB with the registers that Bytes returned. -/
theorem annexHash (user : Canonical p) (h : StageIn 112 annexArea p H sp g depth I start o
      (Runs ((annexed script).1 + 111) sp g) (annexFields link q ptr len cap) cost size msg s)
    (code : Linked p I start (annexed script)) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      StageIn 112 annexArea p H sp g depth I start o
        (Calls btcdAMD64HashBBase ((annexed script).1 + 116) sp g)
        (annexFields link q ptr len cap) cost size msg u ∧
        u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 ∧
        u.mem = storeLE 8 s.mem (sp - 8) ((annexed script).1 + 116) := by
  refine from_pc h.run.pc ?_
  have text := code.now h.seat.locals.frame
  have ex := code.1
  have run := h.run
  cases script <;>
  · dsimp only [annexed, Bool.false_eq_true, ↓reduceIte] at text ex ⊢
    x86_block text
    simp only [run.stack]
    exact ⟨below user h.seat.locals.frame deep, by dsimp only; decide, _, .refl,
      asks h.seat deep h.short (enters% run) (by decide), rfl, rfl, rfl,
      congrArg (storeLE _ _ _) (by decide)⟩

end BtcLean.Impl.ISA.X86.Taproot

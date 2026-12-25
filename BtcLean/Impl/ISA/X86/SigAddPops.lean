import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.SigAddFrame

/-!
  # The three pops of btcd's CHECKSIGADD opcode on x86-64

  The opcode looks at the taproot context of the engine. Then it removes the key,
  the number and the signature. This module has the code between these calls.

  Checked claims:
  * With a taproot context every run from the entry asks for the key.
  * After each pop without an error the opcode saves the result in its frame and
    asks for the next item.
  * After a pop with an error the opcode returns this error.
-/

namespace BtcLean.Impl.ISA.X86.SigAdd

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

/-- The frame of the opcode and its argument slots. -/
abbrev addLayout : Layout := ⟨1016, 40⟩

/-- The words of the frame during the first pop. -/
abbrev opened (vm link : Word) : Fields :=
  [(688, 8, vm + 288), (1056, 8, vm), (1016, 8, link)]

/-- The words of the frame during the second pop. -/
abbrev keyed (q : Args) (link : Word) (key : List UInt8) : Fields :=
  [(392, 8, q.key), (352, 8, word key.length), (368, 8, q.keyCap)] ++ opened q.vm link

variable {p : Permissions} {H : GoHeap} {sp g link vm num : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Args} {key : List UInt8} {l : Fields}

/-- With a taproot context the opcode asks for the key. -/
theorem begins (h : Kept p H addLayout sp g depth I start first [(1016, 8, link)] 0 s.mem)
    (code : Linked p I start addText) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs sigAdd (sp + word 1016) g s) (at_ : s.regs 6 = vm)
    (read : UserSpan p.readable (vm + 424) 8)
    (some : ∀ m, Kept p H addLayout sp g depth I start first [(1016, 8, link)] 0 m →
      readLE m (vm + 424) 8 ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H addLayout sp g depth I start first (opened vm link) 0 m ∧
      Enters btcdAMD64NipNBase (sigAdd + 73) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 1016 1008 888 [(1016, 8, link)]
  have full := some _ k
  simp only [at_]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by simpa using full)]
  go_step text run [at_]
  go_put user code k text 1056 8 (vm) rfl
  go_step text run [at_]
  go_put user code k text 688 8 (vm + 288) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode saves the key and asks for the number. -/
theorem keeps (h : Kept p H addLayout sp g depth I start first (opened q.vm link) cost s.mem)
    (code : Linked p I start addText) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (sigAdd + 73) sp g s) (r0 : s.regs 0 = q.key)
    (r3 : s.regs 3 = word key.length) (r1 : s.regs 1 = q.keyCap) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H addLayout sp g depth I start first (keyed q link key) cost m ∧
      Enters btcdAMD64StackPopIntBase (sigAdd + 119) sp g m u ∧ u.regs 0 = q.vm + 288 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  go_step text run [r1]
  go_put user code k text 368 8 (q.keyCap) rfl
  go_step text run [r3]
  go_put user code k text 352 8 (word key.length) rfl
  go_step text run [r0]
  go_put user code k text 392 8 (q.key) rfl
  go_step text run [known% k 688 8 (q.vm + 288)]
  exact ⟨k.get user 688 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The opcode saves the number and asks for the signature. -/
theorem counts (h : Kept p H addLayout sp g depth I start first (keyed q link key) cost s.mem)
    (code : Linked p I start addText) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (sigAdd + 119) sp g s) (r0 : s.regs 0 = num) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H addLayout sp g depth I start first (popped q link num key) cost m ∧
      Enters btcdAMD64NipNBase (sigAdd + 165) sp g m u ∧ u.regs 0 = q.vm + 288 ∧
      u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  go_put user code k text 376 8 (num) rfl
  go_step text run [known% k 688 8 (q.vm + 288)]
  have known := k.get user 688 8 (by decide)
  go_forget k (popped q link num key)
  exact ⟨known, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode returns the error of a pop. PopInt returns it in another register. -/
theorem popFails (h : Kept p H addLayout sp g depth I start first l cost s.mem)
    (mem : (1016, 8, link) ∈ l) (code : Linked p I start addText) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47)
    (place : (k = 73 ∨ k = 165) ∧ s.regs 7 ≠ 0 ∨ k = 119 ∧ s.regs 3 ≠ 0)
    (run : Runs (sigAdd + word k) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 1024) g u ∧ u.mem = s.mem ∧
      u.regs 0 ≠ 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 1016#64) 8 = link := h.holds (1016, 8, link) mem
  rcases place with ⟨rfl | rfl, bad⟩ | ⟨rfl, bad⟩
  all_goals
    refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [ret]
    exact ⟨h.get user 1008 8 (by decide), h.get user 1016 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩, bad⟩

end BtcLean.Impl.ISA.X86.SigAdd

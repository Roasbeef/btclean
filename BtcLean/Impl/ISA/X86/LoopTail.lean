import BtcLean.Impl.ISA.X86.LoopClear
import BtcLean.Impl.ISA.X86.LoopInstall
import BtcLean.Impl.ISA.X86.LoopNextCode
import BtcLean.Impl.ISA.X86.LoopRounds

/-!
  # The end of btcd's Step between two scripts on x86-64

  All cases of Step meet at one place, after the index of the script is set.
  From there Step skips one empty script. Then it installs the next script, or
  it reports that the engine is done.

  Checked claims:
  * Step returns nil. The engine is done if and only if no script is left. If
    there is one, then the tokenizer is before its first opcode.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Step returned nil at the end of a script. The engine goes on with the script
`i`, or it is done. The memory was `m` where the cases of Step meet. -/
structure Turned (H : GoHeap) (a : StackArea) (g vm back : Word) (o : Nat → Word) (S : Scripts)
    (i k : Nat) (m : Memory) (t : State) : Prop where
  /-- Step returned. -/
  run : Runs back (a.sp + 8) g t
  /-- Whether the engine is done, and no error. -/
  reply : t.regs 0 = (if i < k then 0 else 1) ∧ t.regs 3 = 0
  /-- The words of Step and of its callers. -/
  saved : Segwit.Holds t.mem (a.sp - word 248) (stepSaved vm back o)
  /-- The changes. -/
  spent : GoSpent H a.sp (switchWords vm) 0 m t.mem
  /-- The index of the script. -/
  index : readLE t.mem (vm + 152) 8 = word i
  /-- The altstack is empty, no opcode is counted, and no OP_CODESEPARATOR was
  executed. -/
  zeros : readLE t.mem (vm + 328) 8 = 0 ∧ readLE t.mem (vm + 376) 8 = 0 ∧
    readLE t.mem (vm + 168) 8 = 0
  /-- The tokenizer is before the first opcode. -/
  token : i < k → TokenAt vm (S i).2.1 (S i).1.length (S i).2.2 0 t.mem ∧
    readLE t.mem (vm + 208) 4 = 0xffffffff

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm back table : Word}
  {I : Word → Prop} {start : Memory} {s t : State} {n i k : Nat} {S : Scripts} {o : Nat → Word}
  {m : Memory}

/-- The return address is still in the memory. -/
theorem Turned.stays (h : Turned H a g vm back o S i k m t) : readLE t.mem a.sp 8 = back := by
  have := h.saved (248, 8, back) (by simp)
  rwa [show a.sp - word 248 + word 248 = a.sp from BitVec.sub_add_cancel _ _] at this

/-- The words of the callers above the return address. -/
theorem Turned.above (h : Turned H a g vm back o S i k m t) (l : Nat) (lt : l < 6) :
    readLE t.mem (a.sp + word (16 + 8 * l)) 8 = o l := by
  have here := h.saved (264 + 8 * l, 8, o l) (by interval_cases l <;> simp)
  have up : a.sp - word 248 + word (264 + 8 * l) = a.sp + word (16 + 8 * l) := by
    rw [show 264 + 8 * l = 248 + (16 + 8 * l) by omega, word, word, word, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rwa [← up]

/-- The frame of the loop. The other words are those of the memory `first`. -/
theorem Turned.holding {link : Word} {first : Memory}
    (h : Turned H a g vm back (outer first (a.sp - word 248)) S i k m t)
    (hold : Holding link vm a.sp first) : Holding link vm a.sp t.mem := by
  have up (l : Nat) : a.sp - word 248 + word (264 + 8 * l) = a.sp + word (16 + 8 * l) := by
    rw [show 264 + 8 * l = 248 + (16 + 8 * l) by omega, word, word, word, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  refine ⟨(h.above 2 (by decide)).trans ?_, (h.above 3 (by decide)).trans ?_⟩
  · rw [outer, up]
    exact hold.1
  · rw [outer, up]
    exact hold.2

/-- From the place where all cases of Step meet to its return. The index is `n`
there. -/
theorem tail (code : Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep))
    (tables : Opcodes p I start) (user : Canonical p) (f : GoFrame p H a g I m s.mem)
    (deep : 376 ≤ a.depth)
    (saved : Kept p H turnLayout (a.sp - word 248) g (a.depth - 248) I start s.mem
      (stepSaved vm back o) 0 s.mem)
    (e : Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ I s.mem vm
      [(152, 8, word n), (160, 8, 0), (376, 8, 0), (136, 8, word k), (128, 8, table), (80, 2, 0),
        (328, 8, 0)])
    (run : Runs (btcdAMD64EngineStepBase + word 1220) (a.sp - word 248) g s)
    (self : s.regs 2 = vm) (small : k < 2 ^ 62 ∧ n + 1 < 2 ^ 62) (canonical : back.toNat < 2 ^ 47)
    (entry : ∀ i, n ≤ i → i < k → ScriptAt p I start table i (S i).2.1 (S i).2.2 (S i).1) :
    CheckedArrives p s (Turned H a g vm back o S (nextIndex S n k) k s.mem) := by
  have b : Turning p H (a.sp - word 248) g (a.depth - 248) I start s.mem vm back
      o s.mem := ⟨saved, .refl⟩
  refine arrives_bind (Stepping.skips (S := S) b e code user run self
    (by omega) entry) fun t3 ⟨run3, self3, b3, e3⟩ => ?_
  have next : n ≤ nextIndex S n k ∧ nextIndex S n k < 2 ^ 62 := by
    unfold nextIndex
    split <;> omega
  generalize nextIndex S n k = i at e3 next
  have up : a.sp - word 248 + word 256 = a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have finish {u : State} (b : Turning p H (a.sp - word 248) g (a.depth - 248) I
        start s.mem vm back o u.mem)
      (e : Board p H ⟨a.sp - word 248, a.depth - 248, turnLayout.top⟩ I u.mem vm
        [(168, 8, 0), (152, 8, word i), (160, 8, 0), (376, 8, 0), (136, 8, word k),
          (128, 8, table), (80, 2, 0), (328, 8, 0)])
      (run : Runs back (a.sp - word 248 + word 256) g u)
      (reply : u.regs 0 = (if i < k then 0 else 1) ∧ u.regs 3 = 0)
      (token : i < k → TokenAt vm (S i).2.1 (S i).1.length (S i).2.2 0 u.mem ∧
        readLE u.mem (vm + 208) 4 = 0xffffffff) :
      Turned H a g vm back o S i k s.mem u :=
    ⟨by rwa [up] at run, reply, b.kept.holds,
      narrow f (by omega) b.effect saved.holds b.kept.holds, board% e 152 8 (word i),
      ⟨board% e 328 8 (0), board% e 376 8 (0), board% e 168 8 (0)⟩, token⟩
  refine arrives_bind (Stepping.picks b3 e3 code user run3 self3 (by omega) fun lt =>
    entry i next.1 lt) fun t4 ⟨b4, e4, way⟩ => ?_
  by_cases lt : i < k
  · rw [ite_eq_left lt] at way
    obtain ⟨run4, zeros, slice⟩ := way
    refine arrives_bind (Stepping.installs b4 e4 (by simp) code user tables (by omega)
      run4 zeros slice) fun t5 ⟨run5, b5, e5, token, position⟩ => ?_
    have link5 := b5.kept.holds (248, 8, back) (by simp)
    dsimp only at link5
    have code5 := code.now b5.kept.frame
    have area := user.read (b5.kept.frame.held.base b5.kept.frame.held.read)
    dsimp only [Layout.top] at area
    refine arrives_mono (Stepping.goes_on code5 code.1 run5 ⟨by have := area.1; omega,
      fun i lt => area.2 i (by omega)⟩ (by rw [link5]; exact canonical))
      fun t6 ⟨run6, zero, nil, same⟩ => ?_
    rw [link5] at run6
    rw [← same] at b5 e5 token position
    exact finish b5 e5 run6 ⟨by rw [zero, ite_eq_left lt], nil⟩ fun _ => ⟨token, position⟩
  · rw [ite_eq_right lt] at way
    refine arrives_mono (Stepping.finishes b4.kept code user canonical way)
      fun t5 ⟨run5, one, nil, same⟩ => ?_
    rw [← same] at b4 e4
    exact finish b4 e4 run5 ⟨by rw [one, ite_eq_right lt], nil⟩ fun yes => absurd yes lt

end BtcLean.Impl.ISA.X86.Loop

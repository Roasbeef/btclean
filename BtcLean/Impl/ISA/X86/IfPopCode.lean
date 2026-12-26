import BtcLean.Impl.ISA.ConditionalImages
import BtcLean.Impl.ISA.LoopIfMode
import BtcLean.Impl.ISA.X86.BoolBlocks

/-!
  # The blocks of btcd's popIfBool on x86-64

  popIfBool takes the argument of OP_IF and OP_NOTIF off the main stack. Outside
  a tapscript it calls PopBool. In a tapscript the argument must be empty or the
  byte 1.

  Checked claims:
  * The entry reaches PopBool or, in a tapscript, nipN.
  * After nipN, popIfBool returns the value or converts an error.
-/

namespace BtcLean.Impl.ISA.X86.IfPop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (IfMarks)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64PopIfBoolBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨48, 8⟩

variable {p : Permissions} {H : GoHeap} {sp g vm link : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory}
  {rs : List (Word × Nat)} {s : State}

/-- The bit test of the flags. -/
theorem lax_bit (v : Word) (h : v &&& 16384 = 0) :
    (!((v.truncate 32 : BitVec 32).zeroExtend 64).getLsbD 14) = true := by
  bv_decide

/-- The function opens its frame. In a tapscript it asks nipN for the top item,
and otherwise it asks PopBool. -/
theorem opens {strict : Bool}
    (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 48) g s) (at_ : s.regs 0 = vm)
    (flags : Source p H ⟨sp, depth, layout.top⟩ s.mem vm 4)
    (fields : Source p H ⟨sp, depth, layout.top⟩ s.mem (vm + 384) 16)
    (marks : IfMarks vm s.mem strict) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 m ∧
      u.regs 0 = vm + 288 ∧
      if strict then Enters btcdAMD64NipNBase (here + 88) sp g m u ∧
        ((u.regs 3).truncate 32).toInt = 0
      else Enters btcdAMD64PopBoolBase (here + 277) sp g m u := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  rw [at_]
  have version : UserSpan p.readable (vm + 384) 8 := by
    simpa using user.read (fields.1.field 0 8 (by decide))
  have program : UserSpan p.readable (vm + 392) 8 := by
    simpa [BitVec.add_assoc] using user.read (fields.1.field 8 8 (by decide))
  rename_i m _
  have v' : readLE m (vm + 384) 8 = readLE s.mem (vm + 384) 8 := by
    simpa using h.load fields 0 8 (by decide)
  have p' : readLE m (vm + 392) 8 = readLE s.mem (vm + 392) 8 := by
    simpa [word, BitVec.add_assoc] using h.load fields 8 8 (by decide)
  have f' : readLE m vm 4 = readLE s.mem vm 4 := h.word flags
  have write := h.below user deep
  rw [p']
  refine ⟨program, ?_⟩
  cases strict with
  | true =>
    rw [ite_eq_right (by simpa using marks.1)]
    go_step text 75 run [at_, v', p', marks.2]
    refine ⟨version, ?_⟩
    rw [ite_eq_left (by decide)]
    go_step text run [at_]
    exact ⟨write, by dsimp only; decide, _, .refl, _, h, rfl,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩
  | false =>
    obtain ⟨lax, mode⟩ := marks
    by_cases none : readLE s.mem (vm + 392) 8 = 0
    · rw [none, ite_eq_left (by decide)]
      go_step text 266 run [at_, none]
      go_step text run [at_]
      exact ⟨write, by dsimp only; decide, _, .refl, _, h, rfl,
        ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩
    have old := mode.resolve_left none
    rw [ite_eq_right (by simpa using none)]
    go_step text 75 run [at_, v', p', old]
    refine ⟨version, ?_⟩
    rw [ite_eq_right (by decide)]
    go_step text 266 run [at_, v', p', old]
    rw [ite_eq_right (by simpa using none)]
    go_step text 266 run [at_, v', p', old]
    refine ⟨version, ?_⟩
    rw [ite_eq_right (by decide)]
    go_step text 266 run [at_, f']
    have bit : (!(((readLE s.mem vm 4).truncate 32 : BitVec 32).zeroExtend 64).getLsbD 14) =
        true := lax_bit _ lax
    refine ⟨user.read flags.1, ?_⟩
    rw [ite_eq_left bit]
    go_step text run [at_]
    exact ⟨write, by dsimp only; decide, _, .refl, _, h, rfl,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩

/-- The function returns the value or the error of PopBool. -/
theorem hands (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 277) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns the error of nipN. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 88) sp g s) (bad : s.regs 7 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 3 = s.regs 7 ∧ u.regs 1 = s.regs 6 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns the converted error. -/
theorem fails {next : Nat} (which : next = 165 ∨ next = 234) {l : Segwit.Fields}
    (b : Stage p H layout rs sp g depth I start first l cost s.mem) (known : (48, 8, link) ∈ l)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word next) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 3 = btcdAMD64ErrorITabBase ∧ u.regs 1 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) known
  refine from_pc run.pc ?_
  rcases which with rfl | rfl <;>
  · go_step text run [ret, BitVec.add_assoc]
    exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- An argument that is empty or the byte 1 gives its value. -/
theorem minimal {ptr : Word} {bytes : List UInt8}
    (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 88) sp g s) (fine : s.regs 7 = 0)
    (at_ : s.regs 0 = ptr) (size : s.regs 3 = word bytes.length)
    (small : bytes = [] ∨ bytes = [1] ∧ UserSpan p.readable ptr 1 ∧ readLE s.mem ptr 1 = 1) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = (if castToBool bytes then 1 else 0) ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text 183 288 run [fine]
  rw [ite_eq_right (by decide)]
  rcases small with rfl | ⟨rfl, read, one⟩
  · go_step text 183 288 run [size, at_]
    rw [ite_eq_right (by decide)]
    go_step text 183 288 run [size, at_]
    go_step text 288 run [size, at_]
    go_step text run [size, at_]
    rw [ite_eq_left (by decide)]
    go_step text run [ret, BitVec.add_assoc]
    exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
      by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
      ⟨ret, rfl, run.thread, run.low, run.high⟩⟩
  go_step text 183 288 run [size, at_]
  rw [ite_eq_right (by decide)]
  go_step text 183 288 run [size, at_]
  go_step text 183 288 run [size, at_, one]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 288 run [size, at_]
  go_step text run [size, at_]
  rw [ite_eq_right (by decide)]
  go_step text run [size, at_, one]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [size, at_, one]
  go_step text 318 run [size, at_]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The byte test of the function compares the low bytes. -/
theorem other_byte {b : UInt8} (ne : b ≠ 1) :
    ¬(b.toBitVec.zeroExtend 64 <<< 56 == (1 : BitVec 8).zeroExtend 64 <<< 56) = true := by
  rw [beq_iff_eq]
  intro same
  refine ne (UInt8.toBitVec_inj.mp ?_)
  revert same
  generalize b.toBitVec = x
  change _ → x = 1#8
  bv_decide

/-- Every other argument gives an error. The function builds it in its frame and
converts it. -/
theorem rejects {ptr : Word} {n : Nat}
    (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PopIfBool)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 88) sp g s) (fine : s.regs 7 = 0) (at_ : s.regs 0 = ptr)
    (size : s.regs 3 = word n) (short : n < 2 ^ 63)
    (wide : 1 < n ∨ n = 1 ∧ UserSpan p.readable ptr 1 ∧
      ∃ b : UInt8, readLE s.mem ptr 1 = b.toBitVec.zeroExtend 64 ∧ b ≠ 1) :
    CheckedArrives p s fun u => ∃ m next a c, (next = 165 ∨ next = 234) ∧
      Kept p H layout sp g depth I start s.mem
        [(32, 8, c), (24, 8, a), (16, 8, word 58), (48, 8, link)] 0 m ∧
      Enters btcdAMD64ConvTBase (here + word next) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word 16 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 183 288 run [fine]
  rw [ite_eq_right (by decide)]
  go_step text 183 288 run [size, at_]
  rcases wide with more | ⟨rfl, read, b', value, ne⟩
  · have test : (1 : Word).toInt < (word n).toInt := by
      rw [StackWords.word_int short]
      change (1 : Int) < n
      omega
    rw [ite_eq_left (by simpa using test)]
    go_step text run []
    go_put user code k text 16 8 (word 58) rfl
    go_step text run []
    go_put user code k text 24 8 (here + 3492005#64) rfl
    go_step text run []
    go_put user code k text 32 8 (word 65) rfl
    go_step text run []
    exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, 234, _, _, .inr rfl, k,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
      show here + 2832896#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩
  rw [ite_eq_right (by decide)]
  go_step text 183 288 run [size, at_]
  go_step text 183 288 run [size, at_, value]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (other_byte ne)]
  go_step text run []
  go_put user code k text 16 8 (word 58) rfl
  go_step text run []
  go_put user code k text 24 8 (here + 3502709#64) rfl
  go_step text run []
  go_put user code k text 32 8 (word 72) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, 165, _, _, .inl rfl, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2832896#64 = btcdAMD64ScriptErrorTypeBase by decide, rfl⟩

end BtcLean.Impl.ISA.X86.IfPop

import BtcLean.Impl.ISA.X86.LeafHash

/-!
  # The blocks of btcd's output key on x86-64

  TaprootOutputKey clears its result, parses the internal key, hashes the key
  with the Merkle root and then calls the curve arithmetic. A hash moves
  through the frame by pairs of vector moves.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * The function returns at once if the internal key does not parse.
  * The hash and the output key reach their places in the frame unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def keyArea : List (Nat × Nat) := [(0, 136), (136, 80)]

/-- The linked address of the function. -/
abbrev outKey : Word := btcdAMD64TaprootOutputKeyBase

/-- The words that the function saves: its link and the arguments. -/
abbrev keyFields (link : Word) (r : Nat → Word) : Fields :=
  [(176, 8, r 3), (168, 8, r 0), (184, 8, r 1), (192, 8, r 7), (200, 8, r 6), (208, 8, r 8),
    (128, 8, link)]

/-- The registers that hold the arguments. -/
def SameArgs (r q : Nat → Word) : Prop :=
  q 0 = r 0 ∧ q 3 = r 3 ∧ q 1 = r 1 ∧ q 7 = r 7 ∧ q 6 = r 6 ∧ q 8 = r 8

/-- The state of the function in its frame. -/
abbrev InKey := ReadyIn 216 keyArea

variable {p : Permissions} {H : GoHeap} {S sp g link : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- Run two vector moves from offset `i` of the frame to offset `o`. The facts
`a` and `b` tell the words at offset `i`. -/
local macro "vec_move " run:ident user:ident seat:ident text:ident code:ident a:ident b:ident
    i:num o:num m:ident : tactic =>
  `(tactic|
    (x86_block $text
     simp only [zeroAdd, addZero, ($run).stack]
     rw [$a:ident, $b:ident]
     have entry := view $user (o := $i) (n := 16) ($seat).frame (by dsimp only; decide)
     refine ⟨by simpa using entry, putWordsAt $user $seat $code $o (by simp only [word]; bv_decide)
       (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide)
       fun $m $seat $text => ?_⟩))

/-- The prologue saves the arguments, clears the result and calls the parser. -/
theorem keyEnter (user : Canonical p) (code : Linked p I start (outKey, btcdAMD64TaprootOutputKey))
    (h : GoLocals writerAssert p H ⟨S, D, 80⟩ g I start start [(0, 80)] [] 0 s.mem)
    (deep : 144 ≤ D) (call : Calls outKey link S g s) :
    CheckedArrives p s fun u =>
      InKey p H (S - word 136) g (D - 136) I start start
        (Calls btcdAMD64SchnorrParsePubKeyBase (outKey + 88) (S - word 136) g)
        (keyFields link s.regs) 0 u ∧ SameArgs s.regs u.regs := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 136 + word 120 := by simp only [word]; bv_decide
  have base : S - word 136 + word 120 - 120 = S - word 136 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 136, D - 136, 216⟩ g I start start keyArea
      [(128, 8, link)] 0 s.mem := opened call h 136 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 120 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(128, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 208 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 192 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 184 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 176 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero]
  refine putWords user seat code 136 (of_decide_eq_true rfl) (by decide) fun m8 seat _ text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putWordsAt user (seat.forget (l' := keyFields link s.regs) (by simp)) code 152 rfl
    (by simp only [word]; bv_decide) (of_decide_eq_true rfl) (by decide) fun m9 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) (by omega) (enters% run) (by decide), rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- The function returns the error of the parser. -/
theorem keyFail (user : Canonical p) (code : Linked p I start (outKey, btcdAMD64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (Runs (outKey + 88) sp g) l cost s)
    (error : s.regs 3 ≠ 0) (at_ : (128, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 3 = s.regs 3 ∧
      u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 128) 8 = link := h.know (128, 8, _) at_
  have g0 := h.get user (q := 120) (k := 8) (by decide)
  have g1 := h.get user (q := 128) (k := 8) (by decide)
  x86_block text
  rw [ite_eq_right (by simpa using error)]
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical, back, rfl, run.thread, run.low,
    run.high⟩

/-- The function hashes the key and the root. -/
theorem keyHash (user : Canonical p) (code : Linked p I start (outKey, btcdAMD64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (Runs (outKey + 88) sp g) (keyFields link r) cost s)
    (deep : 8 ≤ depth) (none : s.regs 3 = 0) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first (Calls btcdAMD64TapTweakHashBase (outKey + 154) sp g)
        (keyFields link r) cost u ∧ SameArgs r u.regs := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 168) 8 = r 0 := h.know (168, 8, _) (by field_mem)
  have a1 : readLE s.mem (sp + 176) 8 = r 3 := h.know (176, 8, _) (by field_mem)
  have a2 : readLE s.mem (sp + 184) 8 = r 1 := h.know (184, 8, _) (by field_mem)
  have a3 : readLE s.mem (sp + 192) 8 = r 7 := h.know (192, 8, _) (by field_mem)
  have a4 : readLE s.mem (sp + 200) 8 = r 6 := h.know (200, 8, _) (by field_mem)
  have a5 : readLE s.mem (sp + 208) 8 = r 8 := h.know (208, 8, _) (by field_mem)
  x86_block text
  rw [ite_eq_left (by simpa using none)]
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3, a4, a5]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), h.get user (by decide), h.get user (by decide),
    below user h.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked h.locals deep (enters% run) (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The function copies the tweak hash and calls the curve arithmetic. -/
theorem keyCurve (user : Canonical p) (code : Linked p I start (outKey, btcdAMD64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (Runs (outKey + 154) sp g) (keyFields link r) cost s)
    (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first
        (Calls btcdAMD64TaprootOutputKeyFromTweakBase (outKey + 229) sp g) 
        (quad 0 (words s.mem (sp + word 0)) ++ keyFields link r) cost u ∧ u.regs 0 = r 0 ∧
        u.regs 3 = r 3 ∧ u.regs 1 = r 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := h.locals.known 0 (by dsimp only; decide)
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  change GoLocals writerAssert p H ⟨sp, depth, 216⟩ g I start first keyArea
    (quad 0 (words s.mem (sp + word 0)) ++ keyFields link r) cost s.mem at seat
  generalize words s.mem (sp + word 0) = w at seat ⊢
  have c0 : readLE s.mem sp 8 = w 0 := by simpa [word] using seat.holds (0, 8, _) (.head _)
  have c1 : readLE s.mem (sp + 8) 8 = w 1 := seat.holds (8, 8, _) (.tail _ (.head _))
  vec_move run user seat text code c0 c1 0 88 m0
  have c2 : readLE m0 (sp + 16) 8 = w 2 := seat.holds (16, 8, _) (by field_mem)
  have c3 : readLE m0 (sp + (16 + 8)) 8 = w 3 := seat.holds (24, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 16 104 m1
  have seat := seat.forget (l' := quad 88 w ++ keyFields link r) (by
    intro q mem
    simp only [quad, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto)
  have c0 : readLE m1 (sp + 88) 8 = w 0 := seat.holds (88, 8, _) (.head _)
  have c1 : readLE m1 (sp + (88 + 8)) 8 = w 1 := seat.holds (96, 8, _) (.tail _ (.head _))
  vec_move run user seat text code c0 c1 88 0 m2
  have c2 : readLE m2 (sp + (88 + 16)) 8 = w 2 := seat.holds (104, 8, _) (by field_mem)
  have c3 : readLE m2 (sp + (88 + (16 + 8))) 8 = w 3 := seat.holds (112, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 104 16 m3
  have seat := seat.forget (l' := quad 0 w ++ keyFields link r) (by
    intro q mem
    simp only [quad, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto)
  have a0 : readLE m3 (sp + 168) 8 = r 0 := seat.holds (168, 8, _) (by field_mem)
  have a1 : readLE m3 (sp + 176) 8 = r 3 := seat.holds (176, 8, _) (by field_mem)
  have a2 : readLE m3 (sp + 184) 8 = r 1 := seat.holds (184, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- The function copies the output key to the result area and returns. -/
theorem keyLeave (user : Canonical p) (code : Linked p I start (outKey, btcdAMD64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (Runs (outKey + 229) sp g) l cost s)
    (at_ : (128, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 ∧
      ShaReply.argument u.mem (sp + word 136) 32 = ShaReply.argument s.mem (sp + word 32) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 216⟩ g I start first keyArea [] cost u.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have seat := (h.locals.forget (l' := [(128, 8, link)]) (by simpa using at_)).known 32
    (by dsimp only; decide)
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  change GoLocals writerAssert p H ⟨sp, depth, 216⟩ g I start first keyArea
    (quad 32 (words s.mem (sp + word 32)) ++ [(128, 8, link)]) cost s.mem at seat
  have done {q : Memory} (same : ∀ i, i < 4 → words q (sp + word 136) i =
      words s.mem (sp + word 32) i) := argument_words same
  generalize words s.mem (sp + word 32) = w at seat done ⊢
  have c0 : readLE s.mem (sp + 32) 8 = w 0 := seat.holds (32, 8, _) (.head _)
  have c1 : readLE s.mem (sp + (32 + 8)) 8 = w 1 := seat.holds (40, 8, _) (.tail _ (.head _))
  vec_move run user seat text code c0 c1 32 88 m0
  have c2 : readLE m0 (sp + (32 + 16)) 8 = w 2 := seat.holds (48, 8, _) (by field_mem)
  have c3 : readLE m0 (sp + (32 + (16 + 8))) 8 = w 3 := seat.holds (56, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 48 104 m1
  have c0 : readLE m1 (sp + 88) 8 = w 0 := seat.holds (88, 8, _) (by field_mem)
  have c1 : readLE m1 (sp + (88 + 8)) 8 = w 1 := seat.holds (96, 8, _) (by field_mem)
  vec_move run user seat text code c0 c1 88 136 m2
  have c2 : readLE m2 (sp + (88 + 16)) 8 = w 2 := seat.holds (104, 8, _) (by field_mem)
  have c3 : readLE m2 (sp + (88 + (16 + 8))) 8 = w 3 := seat.holds (112, 8, _) (by field_mem)
  vec_move run user seat text code c2 c3 104 152 m3
  have back : readLE m3 (sp + 128) 8 = link := seat.holds (128, 8, _) (by field_mem)
  have g0 := h.get user (q := 120) (k := 8) (by decide)
  have g1 := h.get user (q := 128) (k := 8) (by decide)
  have same := done (quad_words (o := 136) (w := w) fun f mem => seat.holds f (by
    simp only [quad, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto))
  have seat := seat.forget (List.forall_mem_nil _)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, same, seat⟩

end BtcLean.Impl.ISA.X86.Taproot

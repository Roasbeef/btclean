import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoPairs
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoType

/-!
  # The code of chainhash.TaggedHash on x86-64

  TaggedHash looks the tag up in a map of precomputed digests. If the tag is
  not there, it hashes the tag. It then feeds the digest of the tag twice to a
  SHA-256 state in its own frame, and after that every message of its list.

  Checked claims:
  * Every block between two calls runs, for a list of one message.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64TaggedHashBase

/-- The frame of the function and its six argument slots. -/
abbrev layout : Layout := ⟨296, 48⟩

/-- The saved arguments: the tag, the list of messages and its length. -/
abbrev saved (tag len cap list link : Word) : Fields :=
  [(312, 8, len), (320, 8, cap), (328, 8, list), (336, 8, 1), (304, 8, tag), (296, 8, link)]

/-- The frame holds a copy of the 32 bytes at `a` from the offset 56 on. -/
abbrev hashed (m : Memory) (a : Word) : Fields :=
  [(80, 8, readLE m (a + word 24) 8), (72, 8, readLE m (a + word 16) 8),
    (64, 8, readLE m (a + word 8) 8), (56, 8, readLE m a 8)]

/-- The 15 words of the SHA-256 state at the offset 144. -/
abbrev state (v : Nat → Word) : Fields :=
  [(144, 8, v 0), (152, 8, v 1), (160, 8, v 2), (168, 8, v 3), (176, 8, v 4), (184, 8, v 5),
    (192, 8, v 6), (200, 8, v 7), (208, 8, v 8), (216, 8, v 9), (224, 8, v 10), (232, 8, v 11),
    (240, 8, v 12), (248, 8, v 13), (256, 8, v 14)]

variable {p : Permissions} {H : GoHeap} {sp g a tag len cap list link : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

/-- The jump of a successful lookup is taken if the low byte is not zero. -/
private theorem found_test {x : Word} :
    (!((((x.truncate 8).signExtend 64).truncate 32).zeroExtend 64 == (0 : Word))) = true ↔
      x.truncate 8 ≠ 0#8 := by
  bv_decide

/-- The function saves its arguments and looks up the tag. -/
theorem ask (h : Kept p H layout sp g depth I start s.mem [(296, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 296) g s) (tagAt : s.regs 0 = tag) (lenAt : s.regs 3 = len)
    (capAt : s.regs 1 = cap) (listAt : s.regs 7 = list) (one : s.regs 6 = 1)
    (cell : Span (fun x => p.readable x ∧ I x) btcdAMD64PrecomputedTags 8) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved tag len cap list link) 0 m ∧
      Enters btcdAMD64MapAccess2FastStrBase (here + 101) sp g m u ∧
      u.regs 0 = btcdAMD64TagMapTypeBase ∧ u.regs 3 = readLE start btcdAMD64PrecomputedTags 8 ∧
      u.regs 1 = tag ∧ u.regs 7 = len := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 296 288 168 [(296, 8, link)]
  go_put user code k text 304 8 tag tagAt
  go_step text run [one]
  go_put user code k text 336 8 1 rfl
  go_step text run [listAt]
  go_put user code k text 328 8 list rfl
  go_step text run [capAt]
  go_put user code k text 320 8 cap rfl
  go_step text run [lenAt]
  go_put user code k text 312 8 len rfl
  go_step text run [tagAt, lenAt]
  have slot : here + 8858328#64 = btcdAMD64PrecomputedTags := by decide
  have type : here + 2869536#64 = btcdAMD64TagMapTypeBase := by decide
  rw [slot]
  refine ⟨user.read (cell.mono fun _ h => h.1), k.below user deep, by dsimp only; decide, _, .refl,
    _, k, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, type, ?_, rfl, rfl⟩
  exact k.frame.read (cell.mono fun _ h => h.2)

/-- The function copies the result of the lookup. -/
theorem copy (h : Kept p H layout sp g depth I start s.mem (saved tag len cap list link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 101) sp g s) (at_ : s.regs 0 = a)
    (value : Span (fun x => p.readable x ∧ I x) a 32) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (hashed start a ++
        saved tag len cap list link) 0 m ∧
      ((s.regs 3).truncate 8 ≠ 0#8 ∧ Runs (here + 229) sp g u ∧ u.mem = m ∨
        (s.regs 3).truncate 8 = 0#8 ∧ Enters btcdAMD64Sha256Base (here + 180) sp g m u ∧
          u.regs 0 = tag ∧ u.regs 3 = len ∧ u.regs 1 = cap) := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have old (off : Nat) (fits : off + 8 ≤ 32) {m : Memory} {l : Fields}
      (k : Kept p H layout sp g depth I start s.mem l 0 m) :
      readLE m (a + word off) 8 = readLE start (a + word off) 8 :=
    k.frame.read ((value.mono fun _ h => h.2).field off 8 fits)
  have r0 := old 0 (by decide) k
  have r1 := old 8 (by decide) k
  rw [show a + word 0 = a from BitVec.add_zero a] at r0
  go_step text run [at_]
  rw [r0, show readLE s.mem (a + 8) 8 = _ from r1]
  refine ⟨user.read (by simpa [word] using (value.mono fun _ h => h.1).field 0 16 (by decide)),
    ?_⟩
  refine Kept.pair user k code 88 96 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  have r2 := old 16 (by decide) k
  have r3 := old 24 (by decide) k
  go_step text run [at_]
  rw [show readLE _ (a + 16) 8 = _ from r2, show readLE _ (a + 24#64) 8 = _ from r3]
  refine ⟨user.read (by simpa [word] using (value.mono fun _ h => h.1).field 16 16 (by decide)),
    ?_⟩
  refine Kept.pair user k code 104 112 rfl (of_decide_eq_true rfl) (by decide)
    fun _ k text => ?_
  have k0 := k.holds (88, 8, readLE start a 8) (by field_mem)
  have k1 := k.holds (96, 8, readLE start (a + word 8) 8) (by field_mem)
  go_step text run []
  rw [show readLE _ (sp + 88) 8 = _ from k0, show readLE _ (sp + 96#64) 8 = _ from k1]
  refine ⟨k.get user 88 16 (by decide), ?_⟩
  refine Kept.pair user k code 56 64 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  have k2 := k.holds (104, 8, readLE start (a + word 16) 8) (by field_mem)
  have k3 := k.holds (112, 8, readLE start (a + word 24) 8) (by field_mem)
  go_step text run []
  rw [show readLE _ (sp + 104#64) 8 = _ from k2, show readLE _ (sp + 112#64) 8 = _ from k3]
  refine ⟨k.get user 104 16 (by decide), ?_⟩
  refine Kept.pair user k code 72 80 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_forget k (hashed start a ++ saved tag len cap list link)
  go_step text run []
  by_cases none : (s.regs 3).truncate 8 = 0#8
  · rw [ite_eq_right (found_test.mp · none)]
    go_step text run [known% k 304 8 tag, known% k 312 8 len, known% k 320 8 cap]
    exact ⟨k.get user 304 8 (by decide), k.get user 312 8 (by decide), k.get user 320 8 (by decide),
      k.below user deep, by dsimp only; decide, _, .refl, _, k,
      .inr ⟨none, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl,
        rfl⟩⟩
  rw [ite_eq_left (found_test.mpr none)]
  exact ⟨by dsimp only; decide, _, .refl, _, k,
    .inl ⟨none, ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl⟩⟩

/-- The function copies the digest that it has computed. -/
theorem copied (h : Kept p H layout sp g depth I start s.mem (saved tag len cap list link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p)
    (run : Runs (here + 180) sp g s) :
    CheckedArrives p s fun u => Runs (here + 229) sp g u ∧
      Kept p H layout sp g depth I start s.mem (hashed s.mem sp ++ saved tag len cap list link)
        0 u.mem := by
  have ex := code.1
  have k := (((h.peek 0 (by decide)).peek 8 (by decide)).peek 16 (by decide)).peek 24 (by decide)
  have text := code.now k.frame
  dsimp only at text ex
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  rw [zero] at k
  refine from_pc run.pc ?_
  go_step text run []
  refine ⟨by simpa [word] using k.get user 0 16 (by decide), ?_⟩
  refine Kept.pair user k code 88 96 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  have r2 := k.holds (16, 8, readLE s.mem (sp + word 16) 8) (by field_mem)
  have r3 := k.holds (24, 8, readLE s.mem (sp + word 24) 8) (by field_mem)
  go_step text run []
  rw [show readLE _ (sp + 16) 8 = _ from r2, show readLE _ (sp + 24#64) 8 = _ from r3]
  refine ⟨k.get user 16 16 (by decide), ?_⟩
  refine Kept.pair user k code 104 112 rfl (of_decide_eq_true rfl) (by decide)
    fun _ k text => ?_
  have k0 := k.holds (88, 8, readLE s.mem sp 8) (by field_mem)
  have k1 := k.holds (96, 8, readLE s.mem (sp + word 8) 8) (by field_mem)
  go_step text run []
  rw [show readLE _ (sp + 88) 8 = _ from k0, show readLE _ (sp + 96#64) 8 = _ from k1]
  refine ⟨k.get user 88 16 (by decide), ?_⟩
  refine Kept.pair user k code 56 64 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  have k2 := k.holds (104, 8, readLE s.mem (sp + word 16) 8) (by field_mem)
  have k3 := k.holds (112, 8, readLE s.mem (sp + word 24) 8) (by field_mem)
  go_step text run []
  rw [show readLE _ (sp + 104#64) 8 = _ from k2, show readLE _ (sp + 112#64) 8 = _ from k3]
  refine ⟨k.get user 104 16 (by decide), ?_⟩
  refine Kept.pair user k code 72 80 rfl (of_decide_eq_true rfl) (by decide) fun _ k text => ?_
  go_forget k (hashed s.mem sp ++ saved tag len cap list link)
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, k⟩

/-- The function clears the SHA-256 state in its frame and resets it. -/
theorem clear (h : Kept p H layout sp g depth I start s.mem
      (hashed first a ++ saved tag len cap list link) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 229) sp g s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        (state (fun _ => 0) ++ hashed first a ++ saved tag len cap list link) 0 m ∧
      Enters btcdAMD64ShaResetBase (here + 283) sp g m u ∧ u.regs 0 = sp + word 144 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user code k text run 144 152 [(144, 8), (152, 8)]
  go_wipe user code k text run 160 168 [(160, 8), (168, 8)]
  go_wipe user code k text run 176 184 [(176, 8), (184, 8)]
  go_wipe user code k text run 192 200 [(192, 8), (200, 8)]
  go_wipe user code k text run 208 216 [(208, 8), (216, 8)]
  go_wipe user code k text run 224 232 [(224, 8), (232, 8)]
  go_wipe user code k text run 240 248 [(240, 8)]
  go_wipe user code k text run 248 256 [(248, 8), (256, 8)]
  go_step text run []
  go_forget k (state (fun _ => 0) ++ hashed first a ++ saved tag len cap list link)
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The function feeds the digest of the tag to the state for the first time. -/
theorem feed (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 283) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64ShaWriteBase (here + 309) sp g s.mem u ∧ u.regs 0 = sp + word 144 ∧
      u.regs 3 = sp + word 56 ∧ u.regs 1 = 32 ∧ u.regs 7 = 32 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function feeds the digest of the tag to the state once more. -/
theorem again (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 309) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64ShaWriteBase (here + 335) sp g s.mem u ∧ u.regs 0 = sp + word 144 ∧
      u.regs 3 = sp + word 56 ∧ u.regs 1 = 32 ∧ u.regs 7 = 32 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function feeds the only message to the state. -/
theorem message {v : Nat → Word} (h : Kept p H layout sp g depth I start s.mem
      (state v ++ [(328, 8, list), (336, 8, 1), (296, 8, link)]) 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 335) sp g s)
    (row : Source p H ⟨sp, depth, layout.top⟩ s.mem list 24) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        (state v ++ [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)]) 0 m ∧
      Enters btcdAMD64ShaWriteBase (here + 390) sp g m u ∧ u.regs 0 = sp + word 144 ∧
      u.regs 3 = readLE s.mem list 8 ∧ u.regs 1 = readLE s.mem (list + word 8) 8 ∧
      u.regs 7 = readLE s.mem (list + word 16) 8 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 328 8 list]
  refine ⟨k.get user 328 8 (by decide), ?_⟩
  go_step text run [known% k 336 8 1]
  refine ⟨k.get user 336 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_put user code k text 136 8 0 rfl
  go_step text run []
  go_put user code k text 272 8 list rfl
  have r0 := k.load row 0 8 (by decide)
  rw [show list + BitVec.ofNat 64 0 = list from BitVec.add_zero list] at r0
  go_step text run [r0]
  have field (off : Nat) (fits : off + 8 ≤ 24) : UserSpan p.readable (list + word off) 8 :=
    user.read (row.1.field off 8 fits)
  have f0 := field 0 (by decide)
  rw [show list + word 0 = list from BitVec.add_zero list] at f0
  go_forget k (state v ++ [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)])
  exact ⟨f0, field 8 (by decide), field 16 (by decide), k.below user deep, by dsimp only; decide, _,
    .refl, _, k, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl,
    k.load row 8 8 (by decide), k.load row 16 8 (by decide)⟩

/-- There is no other message, so the function closes the state. -/
theorem close (h : Kept p H layout sp g depth I start s.mem
      [(272, 8, list), (136, 8, 0), (336, 8, 1), (296, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 390) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64ShaSumBase (here + 446) sp g s.mem u ∧ u.regs 0 = sp + word 144 ∧
      u.regs 3 = 0 ∧ u.regs 1 = 0 ∧ u.regs 7 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% k 272 8 list, known% k 136 8 0, known% k 336 8 1]
  refine ⟨k.get user 272 8 (by decide), k.get user 136 8 (by decide), k.get user 336 8 (by decide),
    ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The function saves the slice with the digest and asks for a new hash. -/
theorem alloc (h : Kept p H layout sp g depth I start s.mem [(296, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 446) sp g s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        [(128, 8, s.regs 1), (120, 8, s.regs 3), (264, 8, s.regs 0), (296, 8, link)] 0 m ∧
      Enters btcdAMD64NewObjectBase (here + 479) sp g m u ∧ u.regs 0 = btcdAMD64SingleTypeBase := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 264 8 (s.regs 0) rfl
  go_step text run []
  go_put user code k text 120 8 (s.regs 3) rfl
  go_step text run []
  go_put user code k text 128 8 (s.regs 1) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2899712#64 = btcdAMD64SingleTypeBase by decide⟩

/-- The function copies the digest to the new hash. -/
theorem fill {src size room : Word} (h : Kept p H layout sp g depth I start s.mem
      [(128, 8, room), (120, 8, size), (264, 8, src), (296, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 479) sp g s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(280, 8, s.regs 0), (296, 8, link)] 0 m ∧
      Enters btcdAMD64HashSetBytesBase (here + 517) sp g m u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = src ∧ u.regs 1 = size := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_put user code k text 280 8 (s.regs 0) rfl
  go_step text run [known% k 264 8 src, known% k 120 8 size, known% k 128 8 room]
  go_forget k [(280, 8, s.regs 0), (296, 8, link)]
  exact ⟨k.get user 264 8 (by decide), k.get user 120 8 (by decide), k.get user 128 8 (by decide),
    k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The function returns the address of the hash, because the copy had no
error. -/
theorem leave
    (h : Kept p H layout sp g depth I start first [(280, 8, a), (296, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64TaggedHash)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 517) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Runs link (sp + word 304) g u ∧ u.regs 0 = a ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 296#64) 8 = link := h.holds (296, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [ok, ret, known% h 280 8 a]
  refine ⟨h.get user 280 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  have stack : put (put s.regs 0 a) 2 (((0 : Word).truncate 32).zeroExtend 64) 4 = sp := run.stack
  simp only [stack, ret]
  exact ⟨trivial, trivial, h.get user 288 8 (by decide), h.get user 296 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.TagHash

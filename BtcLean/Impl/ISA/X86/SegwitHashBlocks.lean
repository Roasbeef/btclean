import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.X86.GoMove
import BtcLean.Impl.ISA.X86.SegwitEnv
import BtcLean.Impl.ISA.X86.SegwitFrame

/-!
  # The blocks of calcWitnessSignatureHashRaw on x86-64

  The function compares the index with the number of inputs, asks for the
  object of the result and builds the closure of the serializer. After
  DoubleHashRaw it copies the hash to the object and returns it as a slice.

  Checked claims:
  * The closure captures the eight arguments at the offsets that the
    serializer reads.
-/

namespace BtcLean.Impl.ISA.X86.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Segwit

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64WitnessSignatureHashBase

/-- The words that the entry saves, and the return address. -/
def args (link : Word) (v : Args) : Fields :=
  [(128, 8, link), (136, 8, v.script), (144, 8, v.size), (152, 8, v.cap), (160, 8, v.hashes),
    (168, 4, v.hashType.toBitVec.zeroExtend 64), (176, 8, v.tx), (184, 8, v.index),
    (192, 8, v.amount)]

/-- The argument registers hold the values. -/
def Passes (v : Args) (r : Nat → Word) : Prop :=
  r 0 = v.script ∧ r 3 = v.size ∧ r 1 = v.cap ∧ r 7 = v.hashes ∧
    r 6 = v.hashType.toBitVec.zeroExtend 64 ∧ r 8 = v.tx ∧ r 9 = v.index ∧ r 10 = v.amount

variable {p : Permissions} {H : GoHeap} {sp g link q pc w x : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {r : Nat → Word} {f : Flags}
  {fs : Word} {v : Args} {s : State} {post : State → Prop}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem eight (w : Word) (off : Nat) (q : Memory) :
    readLE (storeLE 8 q (sp + word off) w) (sp + word off) 8 = w := Scan.read_eight _ _ _

/-- The function stores a word and continues with its mapped code. -/
private theorem keep (user : Canonical p) (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (off k : Nat)
    (avoid : Avoid l [(off, k)] 200) (fits : off + k ≤ 128 ∨ 136 ≤ off ∧ off + k ≤ 200)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Kept p H sp g depth I start first ((off, k, x) :: l) cost q →
      Mapped here btcdAMD64WitnessSignatureHash q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post :=
  h.put user off k avoid fits value fun q h => run q h (code.now h.frame)

/-- The function stores 16 bytes that no known field uses. -/
private theorem blank {w' : Word} (user : Canonical p)
    (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (off off' : Nat)
    (avoid : Avoid l [(off, 8)] 200) (avoid' : Avoid l [(off', 8)] 200)
    (fits : off + 16 ≤ 128 ∧ off' + 8 ≤ 128)
    (run : ∀ q, Kept p H sp g depth I start first l cost q →
      Mapped here btcdAMD64WitnessSignatureHash q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (sp + word off) w) (sp + word off') w', fs⟩ post := by
  have h1 := (h.save (w := w) off 8 avoid (.inl (by omega)) (eight _ _ _)).forget (l' := l)
    fun _ mem => .tail _ mem
  have h2 := (h1.save (w := w') off' 8 avoid' (.inl (by omega)) (eight _ _ _)).forget (l' := l)
    fun _ mem => .tail _ mem
  exact ⟨user.write (h.frame.held.high h.frame.held.write (by dsimp only; omega)),
    run _ h2 (code.now h2.frame)⟩

/-- The word below the frame can be written. -/
private theorem below (user : Canonical p) (h : Kept p H sp g depth I start first l cost m)
    (deep : 8 ≤ depth) : UserSpan p.writable (sp - 8) 8 :=
  user.write (h.frame.held.low (k := 8) (n := 8) h.frame.held.write deep (by dsimp only; omega))

/-- The function opens its frame, and the index passes the test. -/
theorem check (h : Kept p H sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (user : Canonical p)
    (run : Runs here (sp + 128) g s) (passes : Passes v s.regs)
    (guard : (readLE s.mem (g + 16) 8).toNat < (sp + 128).toNat)
    (count : UserSpan p.readable (v.tx + 16) 8 ∧ Span I (v.tx + 16) 8)
    (inside : v.index.toInt ≤ (readLE start (v.tx + 16) 8 - 1).toInt) :
    CheckedArrives p s (fun u => Kept p H sp g depth I start first [(128, 8, link)] cost u.mem ∧
      Runs (here + 65) sp g u ∧ Passes v u.regs) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨p0, p3, p1, p7, p6, p8, p9, p10⟩ := passes
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above guard)]
  have bp : sp + 128 - 8 = sp + 120 := by bv_decide
  have down : sp + 120 - 120 = sp := by bv_decide
  x86_block text
  simp only [run.stack, bp]
  refine keep user h code 120 8 (of_decide_eq_true rfl) (by decide) (eight _ _) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, down]
  refine keep user h code 136 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, p8, p9, h.frame.read count.2]
  refine ⟨count.1, ?_⟩
  rw [ite_eq_left (decide_eq_true inside)]
  exact ⟨by dsimp only; decide, _, .refl, h.forget fun q mem => (by
    obtain rfl := List.mem_singleton.mp mem
    field_mem), ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
    p0, p3, p1, p7, p6, p8, p9, p10⟩

/-- The function saves its arguments and asks for the object of the result. -/
theorem enter (h : Kept p H sp g depth I start first [(128, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 65) sp g s) (passes : Passes v s.regs) :
    CheckedArrives p s (fun u => ∃ q, Kept p H sp g depth I start first (args link v) cost q ∧
      Enters btcdAMD64NewObjectBase (here + 140) sp g q u ∧ u.regs 0 = GoType.hash.base) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨p0, p3, p1, p7, p6, p8, p9, p10⟩ := passes
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 160 8 (x := v.hashes) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p7) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 168 4 (x := v.hashType.toBitVec.zeroExtend 64) (of_decide_eq_true rfl)
    (by decide)
    (fun q => (RV64.slot_four _ _ (s.regs 6)).trans (by rw [p6]; bv_decide)) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 176 8 (x := v.tx) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p8) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 184 8 (x := v.index) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p9) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 192 8 (x := v.amount) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p10) fun q0 h text => ?_
  have h := h.forget (l' := [(192, 8, v.amount), (184, 8, v.index), (176, 8, v.tx),
    (168, 4, v.hashType.toBitVec.zeroExtend 64), (160, 8, v.hashes), (128, 8, link)])
    fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> field_mem
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 136 8 (x := v.script) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p0) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 144 8 (x := v.size) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p3) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine keep user h code 152 8 (x := v.cap) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans p1) fun q0 h text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below user h deep, by dsimp only; decide, _, .refl, q0, h.forget fun q mem => (by
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> field_mem),
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (128 + (7 + 2562489)) = _)⟩

/-- The closure of the serializer in the frame. -/
def closure (v : Args) : Fields :=
  [(40, 8, Segwit.here), (48, 8, v.tx), (56, 4, v.hashType.toBitVec.zeroExtend 64),
    (64, 8, v.hashes), (72, 8, v.index), (80, 8, v.script), (88, 8, v.size), (96, 8, v.cap),
    (104, 8, v.amount)]

/-- The function saves the object, builds the closure and calls DoubleHashRaw. -/
theorem build (h : Kept p H sp g depth I start first (args link v) cost s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 140) sp g s) :
    CheckedArrives p s (fun u => ∃ q,
      Kept p H sp g depth I start first ((128, 8, link) :: (112, 8, s.regs 0) :: closure v) cost q ∧
        Enters btcdAMD64DoubleHashRawBase (here + 293) sp g q u ∧ u.regs 0 = sp + 40) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, run.stack, BitVec.reduceAdd]
  refine keep user h code 112 8 (of_decide_eq_true rfl) (by decide) (eight _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, BitVec.reduceAdd]
  refine blank user h code 40 48 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, BitVec.reduceAdd]
  refine blank user h code 56 64 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, BitVec.reduceAdd]
  refine blank user h code 72 80 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, BitVec.reduceAdd]
  refine blank user h code 88 96 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, BitVec.reduceAdd]
  refine blank user h code 96 104 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
    fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, BitVec.reduceAdd]
  refine keep user h code 40 8 (x := Segwit.here) (of_decide_eq_true rfl) (by decide)
    (fun q => (eight _ _ q).trans (by decide)) fun q0 h text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 176 8 (by decide), keep user h code 48 8 (x := v.tx) (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (176, 8, v.tx) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 168 4 (by decide), keep user h code 56 4
    (x := v.hashType.toBitVec.zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (fun q => (RV64.slot_four _ _ _).trans (by
      rw [show readLE q0 (sp + 168) 4 = _ from h.holds (168, 4, _) (by field_mem)]
      dsimp only
      bv_decide)) fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 160 8 (by decide), keep user h code 64 8 (x := v.hashes)
    (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (160, 8, v.hashes) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 184 8 (by decide), keep user h code 72 8 (x := v.index) (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (184, 8, v.index) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 144 8 (by decide), keep user h code 88 8 (x := v.size) (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (144, 8, v.size) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 152 8 (by decide), keep user h code 96 8 (x := v.cap) (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (152, 8, v.cap) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 136 8 (by decide), keep user h code 80 8 (x := v.script)
    (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (136, 8, v.script) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.get user 192 8 (by decide), keep user h code 104 8 (x := v.amount)
    (of_decide_eq_true rfl)
    (by decide) (fun q => (eight _ _ q).trans (h.holds (192, 8, v.amount) (by field_mem)))
    fun q0 h text => ?_⟩
  x86_block text
  simp only [run.stack]
  exact ⟨below user h deep, by dsimp only; decide, _, .refl, q0, h.forget fun q mem => (by
    simp only [closure, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      field_mem),
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, rfl⟩

/-- The function copies the hash to its object and returns the object as a
slice, without an error. -/
theorem leave {o : Word} (h : Kept p H sp g depth I start first [(112, 8, o), (128, 8, link)] cost
    s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHash)) (user : Canonical p)
    (run : Runs (here + 293) sp g s) (canonical : link.toNat < 2 ^ 47)
    (own : GoOwned p H ⟨sp, depth, 200⟩ I o 32 s.mem)
    (free : ∀ i, i < 32 → ¬H.live first (o + word i)) :
    CheckedArrives p s (fun u => Runs link (sp + 136) g u ∧ u.regs 0 = o ∧ u.regs 3 = 32 ∧
      u.regs 1 = 32 ∧ u.regs 7 = 0 ∧ u.regs 6 = 0 ∧ u.mem = moved s.mem sp o ∧
      Kept p H sp g depth I start first [(112, 8, o), (128, 8, link)] cost u.mem) := by
  have cellAt : readLE s.mem (sp + 112) 8 = o := h.holds (112, 8, o) (by field_mem)
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, cellAt]
  have fits : 32 ≤ 200 := by decide
  have access := move_access user h.frame own fits
  have next := halfMoved_read h.frame own fits
  have text' := moved_code (sp := sp) user own text ex
  have text := halfMoved_code (sp := sp) user own text ex
  refine ⟨h.get user 112 8 (by decide), access.1, access.2.1, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp o, _⟩ _
  have half : UserSpan p.writable (o + 16) 16 := access.2.2.2
  have full : moved s.mem sp o = storeLE 8 (storeLE 8 (halfMoved s.mem sp o) (o + 16) _) _ _ := rfl
  have kept : Kept p H sp g depth I start first [(112, 8, o), (128, 8, link)] cost
      (moved s.mem sp o) :=
    h.object own free (moved_bytes _ _ _).1
  have link' : readLE (moved s.mem sp o) (sp + 128) 8 = link :=
    kept.holds (128, 8, link) (by field_mem)
  have popped := kept.get user 120 8 (by decide)
  have linked := kept.get user 128 8 (by decide)
  rw [full] at link' kept text' ⊢
  generalize halfMoved s.mem sp o = m1 at next text text' link' kept ⊢
  x86_block text
  simp only [zeroAdd, next]
  refine ⟨access.2.2.1, half, ?_⟩
  generalize storeLE 8 (storeLE 8 m1 _ _) _ _ = m2 at text' link' kept ⊢
  x86_block text'
  rw [run.stack]
  refine ⟨popped, linked, by erw [link']; exact canonical,
    ⟨link', congrArg (sp + ·) (by decide : (120 : Word) + (8 + 8) = 136), run.thread, run.low,
      run.high⟩, kept⟩

end BtcLean.Impl.ISA.X86.SegwitHash

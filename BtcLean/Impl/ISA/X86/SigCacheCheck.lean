import BtcLean.Impl.ISA.X86.EcdsaCheck
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoPairs
import BtcLean.Impl.ISA.X86.SigCacheContract

/-!
  # The method checkSignature of btcd's signature cache on x86-64

  The method copies the signature hash of the check into a local array, asks
  Exists for the hash, the signature for the cache and the key, and returns
  true on a hit. On a miss it runs verifySigCheck, and if that accepts it
  calls Add with the same arguments and returns true.

  Checked claims:
  * A move of bytes into the frame leaves them there and keeps the other
    known words.
  * Each block of the method reaches the next call or its return: the call of
    memmove for the hash, of Exists with the hash in its argument slots, of
    verifySigCheck on a miss and of Add after an accepted check.
  * A hit and the return after Add give true, a rejected check gives false.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The test of the low byte of a Go bool result is a test of the byte. -/
private theorem low_byte (x : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8 x))) ==
      0) = (x.truncate 8 == 0) := by
  bv_decide

/-- A routine moves bytes from a slice into a range of its own frame that holds
no known word. After the return the range holds the bytes, and the routine
keeps its frame and its known words. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.moved {p : Permissions} {lib : Library} {H : GoHeap}
    {L : Layout} {sp g ret src : Word} {depth cost : Nat} {I : Word → Prop}
    {start first m : Memory} {l : Segwit.Fields} {u : State} {chunk : List UInt8}
    {post : State → Prop} (copies : Copies p lib H)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) (deep : 8 ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (off : Nat) (dstAt : u.regs 0 = sp + word off)
    (srcAt : u.regs 3 = src) (sizeAt : u.regs 1 = word chunk.length)
    (avoid : Segwit.Avoid l [(off, chunk.length)] L.top) (fits : L.Fits off chunk.length)
    (source : Source p H ⟨sp, depth, L.top⟩ m src chunk.length) (bytes : Stored src chunk m)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l cost t.mem →
      Stored (sp + word off) chunk t.mem → Served p lib post t) : Served p lib post u := by
  have hidden := at_.hidden h.frame deep
  have inner := fits.inside
  have area := h.frame.held.write.1
  have base := (h.frame.held.base h.frame.held.write).1
  dsimp only at area base
  have small : chunk.length < 2 ^ 64 := by omega
  have count : (u.regs 1).toNat = chunk.length := by
    rw [sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have mid : Kept p H L sp g depth I start first l cost u.mem := by
    simpa using h.step (rs := []) hidden (fun q mem => ⟨(h.inside q mem), nofun⟩) nofun
  have keep : Stored src chunk u.mem := fun i hi =>
    (hidden.kept _ (source.2.1.2 i hi) fun _ mem => by cases mem).trans (bytes i hi)
  have below : Span (StackArea.mk (u.regs 4) 0 8).Off (sp + word off) chunk.length := by
    refine ⟨(h.frame.held.high h.frame.held.write inner).1, fun i hi => ?_⟩
    unfold StackArea.Off
    rw [at_.1.stack]
    dsimp only
    have : sp + word off + BitVec.ofNat 64 i - (sp - 8 - word 0) = word (off + i + 8) := by
      rw [word, word, word, BitVec.ofNat_add, BitVec.ofNat_add]
      simp only [BitVec.ofNat_eq_ofNat]
      abel
    rw [this, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine (copies I start u (at_.enter h.frame text deep (by omega) canonical)
    (by rw [srcAt, count]; exact source.1)
    (by rw [dstAt, count]; exact h.frame.held.high h.frame.held.write inner)
    (by rw [dstAt, count]; exact below)).run fun t ⟨back, mem⟩ => ?_
  rw [dstAt, srcAt] at mem
  have writes : Changes [(sp + word off, chunk.length)] u.mem t.mem := by
    intro x gap
    have far := gap _ (List.mem_singleton_self _)
    rw [mem]
    simp only [LegacyBuffer.move, LegacyBuffer.replace]
    rw [count, ite_eq_right (by dsimp only at far; omega)]
  have kept := mid.wrote (k := 0) (rs := [(off, chunk.length)]) writes (Nat.zero_le _)
    (fun w mem => .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩)
    avoid (by simpa using fits)
  refine next t (at_.back back) kept fun i hi => ?_
  rw [mem, LegacyBuffer.move_byte i (by rw [count]; exact hi)]
  exact keep i hi

namespace Method

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64SigCacheCheckBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨128, 16⟩

variable {p : Permissions} {H : GoHeap} {sp g link sc a q : Word} {depth : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- From its entry the method saves the cache and the check in its argument
slots and calls memmove to copy the 32 bytes of the hash to the offset 88. -/
theorem invoke (h : Kept p H layout sp g depth I start first [(128, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 128) g s) (at0 : s.regs 0 = sc)
    (at3 : s.regs 3 = a) (source : Source p H ⟨sp, depth, layout.top⟩ first a 104)
    (holds : Segwit.Holds first a [(80, 8, q), (88, 8, 32)]) (apart : q ≠ sp + word 88) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(144, 8, a), (136, 8, sc), (128, 8, link)] 0 m ∧
      Enters btcdAMD64MemmoveBase (here + 85) sp g m u ∧ u.regs 0 = sp + word 88 ∧
      u.regs 3 = q ∧ u.regs 1 = 32 := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 128) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 128).toNat := by
    rw [guard.2]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 128 - 8 = sp + word 120 := by rw [word, word]; bv_decide
  have down : sp + word 120 - 120 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 120 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [down, zero_add_word, BitVec.reduceAdd]
  go_put user code h text 136 8 sc at0
  go_store user code h text run 144 8 a at3
  go_wipe user code h text run 88 96 []
  go_wipe user code h text run 104 112 []
  have v1 : readLE _ (a + 80) 8 = q := (h.load source 80 8 (by decide)).trans
    (holds (80, 8, q) (by field_mem))
  have v2 : readLE _ (a + 88) 8 = 32 := (h.load source 88 8 (by decide)).trans
    (holds (88, 8, 32) (by field_mem))
  go_step text run [at3, v1, v2]
  have may (off : Nat) (fits : off + 8 ≤ 104) := user.read (source.1.field off 8 fits)
  refine ⟨may 80 (by decide), may 88 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨rfl, rfl, ?_⟩
  have differ : (q == sp + 88) = false := by simpa using apart
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte, differ, Bool.false_eq_true, BitVec.add_assoc,
    BitVec.reduceAdd]
  go_forget h [(144, 8, a), (136, 8, sc), (128, 8, link)]
  x86_block text
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

variable {cost : Nat} {k kn kc c cn cc w0 w1 w2 w3 : Word}

/-- After memmove the method copies the four words of the hash into the
argument slots and calls Exists with the cache, the signature for the cache and
the key. -/
theorem lookup
    (h : Kept p H layout sp g depth I start first [(144, 8, a), (136, 8, sc), (128, 8, link),
      (88, 8, w0), (96, 8, w1), (104, 8, w2), (112, 8, w3)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 85) sp g s)
    (source : Source p H ⟨sp, depth, layout.top⟩ first a 104)
    (holds : Segwit.Holds first a [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn),
      (72, 8, cc)]) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(0, 8, w0), (8, 8, w1), (16, 8, w2), (24, 8, w3),
        (144, 8, a), (136, 8, sc), (128, 8, link), (88, 8, w0), (96, 8, w1), (104, 8, w2),
        (112, 8, w3)] cost m ∧
      Enters btcdAMD64SigCacheExistsBase (here + 159) sp g m u ∧ u.regs 0 = sc ∧
      u.regs 3 = c ∧ u.regs 1 = cn ∧ u.regs 7 = cc ∧ u.regs 6 = k ∧ u.regs 8 = kn ∧
      u.regs 9 = kc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have load (off : Nat) {x : Word} (fits : off + 8 ≤ 104) (known : (off, 8, x) ∈
      [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn), (72, 8, cc)]) :
      readLE s.mem (a + BitVec.ofNat 64 off) 8 = x :=
    (h.load source off 8 fits).trans (holds (off, 8, x) known)
  have l56 : readLE s.mem (a + 56) 8 = c := load 56 (by decide) (by field_mem)
  have l64 : readLE s.mem (a + 64) 8 = cn := load 64 (by decide) (by field_mem)
  have l72 : readLE s.mem (a + 72) 8 = cc := load 72 (by decide) (by field_mem)
  have l8 : readLE s.mem (a + 8) 8 = k := load 8 (by decide) (by field_mem)
  have l16 : readLE s.mem (a + 16) 8 = kn := load 16 (by decide) (by field_mem)
  have l24 : readLE s.mem (a + 24) 8 = kc := load 24 (by decide) (by field_mem)
  have l96 : readLE s.mem (sp + 96#64) 8 = w1 := known% h 96 8 w1
  go_step text run [known% h 136 8 sc, known% h 144 8 a, known% h 88 8 w0, l96, l56, l64, l72,
    l8, l16, l24]
  have may (off : Nat) (fits : off + 8 ≤ 104) := user.read (source.1.field off 8 fits)
  refine ⟨h.get user 136 8 (by decide), h.get user 144 8 (by decide), may 56 (by decide),
    may 64 (by decide), may 72 (by decide), may 8 (by decide), may 16 (by decide),
    may 24 (by decide), h.get user 88 16 (by decide), ?_⟩
  rw [show Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 s.mem sp w0) (sp + 8) w1 =
    Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 s.mem (sp + word 0) w0) (sp + word 8) w1 by
    rw [word, word, BitVec.add_zero]; rfl,
    show UserSpan p.writable sp 16 = UserSpan p.writable (sp + word 0) 16 by
    rw [word, BitVec.add_zero]]
  refine Kept.pair user h code 0 8 rfl (of_decide_eq_true rfl) (by decide) fun m1 h text => ?_
  have l104 : readLE m1 (sp + 104#64) 8 = w2 := known% h 104 8 w2
  have l112 : readLE m1 (sp + 112#64) 8 = w3 := known% h 112 8 w3
  go_step text run [l104, l112]
  refine ⟨h.get user 104 16 (by decide), ?_⟩
  rw [show Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m1 (sp + 16) w2) (sp + 24#64) w3 =
    Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m1 (sp + word 16) w2) (sp + word 24) w3 from rfl,
    show UserSpan p.writable (sp + 16) 16 = UserSpan p.writable (sp + word 16) 16 from rfl]
  refine Kept.pair user h code 16 24 rfl (of_decide_eq_true rfl) (by decide) fun m2 h text => ?_
  go_forget h [(0, 8, w0), (8, 8, w1), (16, 8, w2), (24, 8, w3), (144, 8, a), (136, 8, sc),
    (128, 8, link), (88, 8, w0), (96, 8, w1), (104, 8, w2), (112, 8, w3)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- After Exists, a nonzero low byte makes the method return 1 to its
caller, with the memory unchanged. -/
theorem found
    (h : Kept p H layout sp g depth I start first [(144, 8, a), (128, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 159) sp g s)
    (hit : (s.regs 0).truncate 8 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 0 = 1 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  have miss : (BitVec.truncate 8 (s.regs 0) == 0) = false := beq_eq_false_iff_ne.mpr hit
  simp only [low_byte, miss, Bool.not_false, ↓reduceIte, BitVec.reduceAdd, BitVec.reduceOfInt]
  have link' : readLE s.mem (sp + 128#64) 8 = link := h.holds (128, 8, link) (by field_mem)
  go_step text run [link']
  exact ⟨h.get user 120 8 (by decide), h.get user 128 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- After Exists, a zero low byte makes the method call verifySigCheck with
the check. -/
theorem missed {l : Segwit.Fields}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 159) sp g s) (known : (144, 8, a) ∈ l)
    (miss : (s.regs 0).truncate 8 = 0) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first l cost m ∧
      Enters btcdAMD64VerifySigCheckBase (here + 177) sp g m u ∧ u.regs 0 = a := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  have zero : (BitVec.truncate 8 (s.regs 0) == 0) = true := beq_iff_eq.mpr miss
  simp only [low_byte, zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  have a' : readLE s.mem (sp + 144) 8 = a := h.holds (144, 8, a) known
  go_step text run [a']
  exact ⟨h.get user 144 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- After verifySigCheck, a nonzero low byte makes the method call Add with
the same arguments as Exists. -/
theorem accepted
    (h : Kept p H layout sp g depth I start first [(144, 8, a), (136, 8, sc), (128, 8, link),
      (88, 8, w0), (96, 8, w1), (104, 8, w2), (112, 8, w3)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 177) sp g s)
    (source : Source p H ⟨sp, depth, layout.top⟩ first a 104)
    (holds : Segwit.Holds first a [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn),
      (72, 8, cc)]) (good : (s.regs 0).truncate 8 ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(0, 8, w0), (8, 8, w1), (16, 8, w2), (24, 8, w3),
        (144, 8, a), (136, 8, sc), (128, 8, link), (88, 8, w0), (96, 8, w1), (104, 8, w2),
        (112, 8, w3)] cost m ∧
      Enters btcdAMD64SigCacheAddBase (here + 252) sp g m u ∧ u.regs 0 = sc ∧
      u.regs 3 = c ∧ u.regs 1 = cn ∧ u.regs 7 = cc ∧ u.regs 6 = k ∧ u.regs 8 = kn ∧
      u.regs 9 = kc := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  have nonzero : (BitVec.truncate 8 (s.regs 0) == 0) = false := beq_eq_false_iff_ne.mpr good
  simp only [low_byte, nonzero, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
  have load (off : Nat) {x : Word} (fits : off + 8 ≤ 104) (known : (off, 8, x) ∈
      [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn), (72, 8, cc)]) :
      readLE s.mem (a + BitVec.ofNat 64 off) 8 = x :=
    (h.load source off 8 fits).trans (holds (off, 8, x) known)
  have l56 : readLE s.mem (a + 56) 8 = c := load 56 (by decide) (by field_mem)
  have l64 : readLE s.mem (a + 64) 8 = cn := load 64 (by decide) (by field_mem)
  have l72 : readLE s.mem (a + 72) 8 = cc := load 72 (by decide) (by field_mem)
  have l8 : readLE s.mem (a + 8) 8 = k := load 8 (by decide) (by field_mem)
  have l16 : readLE s.mem (a + 16) 8 = kn := load 16 (by decide) (by field_mem)
  have l24 : readLE s.mem (a + 24) 8 = kc := load 24 (by decide) (by field_mem)
  have l96 : readLE s.mem (sp + 96#64) 8 = w1 := known% h 96 8 w1
  go_step text run [known% h 136 8 sc, known% h 144 8 a, known% h 88 8 w0, l96, l56, l64, l72,
    l8, l16, l24]
  have may (off : Nat) (fits : off + 8 ≤ 104) := user.read (source.1.field off 8 fits)
  refine ⟨h.get user 144 8 (by decide), may 56 (by decide),
    may 64 (by decide), may 72 (by decide), may 8 (by decide), may 16 (by decide),
    may 24 (by decide), h.get user 88 16 (by decide), ?_⟩
  rw [show Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 s.mem sp w0) (sp + 8) w1 =
    Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 s.mem (sp + word 0) w0) (sp + word 8) w1 by
    rw [word, word, BitVec.add_zero]; rfl,
    show UserSpan p.writable sp 16 = UserSpan p.writable (sp + word 0) 16 by
    rw [word, BitVec.add_zero]]
  refine Kept.pair user h code 0 8 rfl (of_decide_eq_true rfl) (by decide) fun m1 h text => ?_
  have l104 : readLE m1 (sp + 104#64) 8 = w2 := known% h 104 8 w2
  have l112 : readLE m1 (sp + 112#64) 8 = w3 := known% h 112 8 w3
  go_step text run [l104, l112]
  refine ⟨h.get user 104 16 (by decide), ?_⟩
  rw [show Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m1 (sp + 16) w2) (sp + 24#64) w3 =
    Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m1 (sp + word 16) w2) (sp + word 24) w3 from rfl,
    show UserSpan p.writable (sp + 16) 16 = UserSpan p.writable (sp + word 16) 16 from rfl]
  refine Kept.pair user h code 16 24 rfl (of_decide_eq_true rfl) (by decide) fun m2 h text => ?_
  go_forget h [(0, 8, w0), (8, 8, w1), (16, 8, w2), (24, 8, w3), (144, 8, a), (136, 8, sc),
    (128, 8, link), (88, 8, w0), (96, 8, w1), (104, 8, w2), (112, 8, w3)]
  have l136 : readLE m2 (sp + 136) 8 = sc := known% h 136 8 sc
  go_step text run [l136]
  exact ⟨h.get user 136 8 (by decide), h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- After verifySigCheck, a zero low byte makes the method return 0 to its
caller, with the memory unchanged. -/
theorem rejected {l : Segwit.Fields}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 177) sp g s) (known : (128, 8, link) ∈ l)
    (bad : (s.regs 0).truncate 8 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  have zero : (BitVec.truncate 8 (s.regs 0) == 0) = true := beq_iff_eq.mpr bad
  simp only [low_byte, zero, ↓reduceIte, BitVec.reduceAdd, BitVec.reduceOfInt]
  have link' : readLE s.mem (sp + 128#64) 8 = link := h.holds (128, 8, link) known
  go_step text run [link']
  exact ⟨h.get user 120 8 (by decide), h.get user 128 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

/-- After Add the method returns 1 to its caller, with the memory
unchanged. -/
theorem added {l : Segwit.Fields}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64SigCacheCheck)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 252) sp g s)
    (known : (128, 8, link) ∈ l) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 0 = 1 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have link' : readLE s.mem (sp + 128#64) 8 = link := h.holds (128, 8, link) known
  go_step text run [link']
  exact ⟨h.get user 120 8 (by decide), h.get user 128 8 (by decide), canonical, rfl, rfl,
    run.thread, run.low, run.high⟩

end Method

end BtcLean.Impl.ISA.X86.SigCache

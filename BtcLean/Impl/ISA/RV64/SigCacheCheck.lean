import BtcLean.Impl.ISA.RV64.SigCacheContract
import BtcLean.Impl.ISA.RV64.SigCacheLoop
import BtcLean.Impl.ISA.RV64.TagHashCode
import BtcLean.Impl.ISA.RV64.TaprootTools

/-!
  # The method checkSignature of btcd's signature cache on RV64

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

namespace BtcLean.Impl.ISA.RV64.Buffer.Stage

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret src : Word} {depth cost n : Nat} {I : Word → Prop} {start first m : Memory}
  {l : Fields} {u : State} {post : State → Prop}

/-- The four current words at a place in the frame are known words. -/
theorem known (b : Stage p H L rs sp g depth I start first l cost m) (o : Nat)
    (inner : o + 32 ≤ L.top) :
    Stage p H L rs sp g depth I start first (quad o (words m (sp + word o)) ++ l) cost m := by
  have at_ (i : Nat) : words m (sp + word o) i = readLE m (sp + word (o + 8 * i)) 8 := by
    rw [words, BitVec.add_assoc]
    exact congrArg (fun x => readLE m (sp + x) 8) (BitVec.ofNat_add _ _).symm
  simp only [quad, at_, List.cons_append, List.nil_append]
  exact (((b.peek (o + 24) (by omega)).peek (o + 16) (by omega)).peek (o + 8) (by omega)).peek o
    (by omega)

/-- A routine moves bytes into a range of its own frame that holds no known
word. After the return the range holds the bytes, and the routine keeps its
frame and its known words. -/
theorem moved (moves : Moves p lib) (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove)) (even : ret &&& ~~~1 = ret)
    (off : Nat) (dst : u.regs 10 = sp + word off) (r11 : u.regs 11 = src)
    (size : (u.regs 12).toNat = n) (avoid : Avoid l [(off, n)] L.top) (fits : L.Fits off n)
    (source : Span p.readable src n)
    (next : ∀ t, Runs ret sp g t → Stage p H L rs sp g depth I start first l cost t.mem →
      (∀ i, i < n → t.mem (sp + word off + word i) = m (src + word i)) → Served p lib post t) :
    Served p lib post u := by
  have f := b.kept.frame
  refine moves.run ⟨at_.run.pc, by rw [at_.mem]; exact text.now f, by rw [at_.link]; exact even,
    by rw [r11, size]; exact source,
    by rw [dst, size]; exact f.held.high f.held.write fits.inside⟩ fun t reply => ?_
  have moved := reply.mem
  rw [dst, r11, at_.mem] at moved
  have writes : Changes [(sp + word off, n)] m t.mem := by
    rw [moved]
    exact .framed (by rw [← size]; exact LegacyBuffer.move_frame _ _ _ _)
      (List.mem_singleton_self _)
  have e : GoEffect p writerAssert H sp [(sp + word off, n)] 0 m t.mem :=
    f.own fits.inside ⟨_, List.mem_singleton_self _, .refl _⟩ writes
  refine next t (at_.back ⟨reply.pc, reply.stack, reply.thread⟩)
    ((b.visit (parts := [(off, n)]) (by simpa using e) avoid (by simpa using fits)).weaken le_rfl)
    fun i hi => ?_
  rw [moved, LegacyBuffer.move_byte i (by rw [size]; exact hi)]

end BtcLean.Impl.ISA.RV64.Buffer.Stage

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.HashSet (moveJump move_stub)
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64SigCacheCheckBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨136, 16⟩

/-- The saved arguments, the cache and the check, and the return address. -/
abbrev saved (sc a link : Word) : Fields := [(144, 8, sc), (152, 8, a), (0, 8, link)]

/-- The words of a check that the method passes to Exists and Add: the key and
the signature for the cache. -/
abbrev asked (k kn kc c cn cc : Word) : Fields :=
  [(8, 8, k), (16, 8, kn), (24, 8, kc), (56, 8, c), (64, 8, cn), (72, 8, cc)]

variable {p : Permissions} {H : GoHeap} {sp g link sc a q : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- An aligned word of the check can be read. -/
private theorem may (record : Span (fun x => p.readable x ∧ I x) a 104)
    (aligned : a.toNat % 8 = 0) (off : Nat) (fits : off + 8 ≤ 104) (even : off % 8 = 0) :
    DataAccess p.readable (a + BitVec.ofNat 64 off) 8 :=
  (Taproot.field record aligned off 8 fits (.inr rfl) even).1

/-- It has the value that it had at the start. -/
private theorem value {l : Fields} {x : Word} {m : Memory} (b : On l cost m)
    (record : Span (fun x => p.readable x ∧ I x) a 104) (off : Nat) (fits : off + 8 ≤ 104)
    (known : readLE start (a + word off) 8 = x) : readLE m (a + BitVec.ofNat 64 off) 8 = x :=
  (b.kept.frame.read ((record.field off 8 fits).mono fun _ h => h.2)).trans known

/-- The words that the method passes on have the values that they had at the
start. -/
private theorem got {l : Fields} {x k kn kc c cn cc : Word} {m : Memory} (b : On l cost m)
    (record : Span (fun x => p.readable x ∧ I x) a 104)
    (holds : Segwit.Holds start a (asked k kn kc c cn cc)) (off : Nat) (fits : off + 8 ≤ 104)
    (known : (off, 8, x) ∈ asked k kn kc c cn cc) : readLE m (a + BitVec.ofNat 64 off) 8 = x :=
  value b record off fits (holds (off, 8, x) known)

/-- `ask% b record holds off x` is the fact that a load of the word at the
offset `off` of the check gives `x`. -/
local macro "ask% " b:ident record:ident holds:ident off:num x:term:max : term =>
  `(show readLE _ (_ + $off) 8 = $x from got $b $record $holds $off (by decide) (by field_mem))

/-- From its entry the method clears a local array, saves the cache and the
check in its argument slots and calls memmove to copy the 32 bytes of the hash
to the offset 96. -/
theorem invoke (b : On [] cost s.mem) (code : Linked p I start (here, btcdRV64SigCacheCheck))
    (jump : Linked p I start moveJump) (run : Runs here (sp + word 136) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = sc) (r11 : s.regs 11 = a)
    (record : Span (fun x => p.readable x ∧ I x) a 104) (aligned : a.toNat % 8 = 0)
    (holds : Segwit.Holds start a [(80, 8, q), (88, 8, 32)]) (apart : q ≠ sp + word 96) :
    CheckedArrives p s fun u => On (saved sc a link) cost u.mem ∧
      Enters btcdRV64MemmoveBase (here + 126) sp g u.mem u ∧ u.regs 10 = sp + word 96 ∧
      u.regs 11 = q ∧ u.regs 12 = 32 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have clear := code.part (sub := ByteLoop.zeros) 46 (by decide) (by decide) (by decide +kernel)
  refine from_pc run.pc ?_
  desk_open code b text run 136 128 back
  rv_step text 46 run []
  refine from_pc (a := here + word 46) rfl ?_
  refine CheckedArrives.next (b.wipe (off := 96) clear rfl (by rw [BitVec.add_assoc]; rfl) rfl
    run.thread (of_decide_eq_true rfl) (.inl (by decide))) fun u ⟨run, keep, b⟩ => ?_
  have text := code.now b.kept.frame
  dsimp only at text keep b
  have u10 : u.regs 10 = sc := (keep 10 (by decide)).trans r10
  have u11 : u.regs 11 = a := (keep 11 (by decide)).trans r11
  refine from_pc (a := here + 84#64) (run.pc.trans (by decide)) ?_
  have wide : readLE u.mem (a + 88) 8 = 32 :=
    value b record 88 (by decide) (holds (88, 8, 32) (by field_mem))
  rv_step text run [u11, wide]
  refine ⟨may record aligned 88 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 96#64) rfl ?_
  rv_step text run [u10]
  desk_put code b text 144 sc rfl
  rv_step text run [u11]
  desk_put code b text 152 a rfl
  rv_step text run [u11, show readLE _ (a + 80) 8 = q from
    value b record 80 (by decide) (holds (80, 8, q) (by field_mem))]
  refine ⟨may record aligned 80 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by simpa using Ne.symm apart)]
  refine from_pc (a := here + 116#64) rfl ?_
  rv_step text run []
  desk_forget b (saved sc a link)
  refine from_pc (a := moveJump.1) (by dsimp only; decide) ?_
  refine move_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

variable {k kn kc c cn cc : Word} {w : Nat → Word} {l : Fields}

/-- After memmove the method copies the four words of the hash into the
argument slots and calls Exists with the cache, the signature for the cache and
the key. -/
theorem lookup (b : On (quad 96 w ++ saved sc a link) cost s.mem)
    (code : Linked p I start (here, btcdRV64SigCacheCheck)) (run : Runs (here + 126) sp g s)
    (record : Span (fun x => p.readable x ∧ I x) a 104) (aligned : a.toNat % 8 = 0)
    (holds : Segwit.Holds start a (asked k kn kc c cn cc)) :
    CheckedArrives p s fun u =>
      On (quad 8 w ++ (quad 96 w ++ saved sc a link)) cost u.mem ∧
      Enters btcdRV64SigCacheExistsBase (here + 236) sp g u.mem u ∧ u.regs 10 = sc ∧
      u.regs 11 = c ∧ u.regs 12 = cn ∧ u.regs 13 = cc ∧ u.regs 14 = k ∧ u.regs 15 = kn ∧
      u.regs 16 = kc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have loop := code.part (sub := ByteLoop.fromHash) 158 (by decide) (by decide) (by decide +kernel)
  refine from_pc run.pc ?_
  rv_step text run [slot% b 144 8 sc, slot% b 152 8 a, ask% b record holds 56 c]
  refine ⟨b.kept.load 144 (by decide) rfl, b.kept.load 152 (by decide) rfl,
    may record aligned 56 (by decide) rfl, ?_⟩
  desk_put code b text 128 c rfl
  rv_step text 158 run [ask% b record holds 64 cn, ask% b record holds 72 cc,
    ask% b record holds 8 k, ask% b record holds 16 kn,
    ask% b record holds 24 kc]
  refine ⟨may record aligned 64 (by decide) rfl, may record aligned 72 (by decide) rfl,
    may record aligned 8 (by decide) rfl, may record aligned 16 (by decide) rfl,
    may record aligned 24 (by decide) rfl, ?_⟩
  refine from_pc (a := here + word 158) rfl ?_
  refine CheckedArrives.next (b.loop (off := 8) (src := sp + word 96) loop
    (ByteLoop.roundHash loop.1) rfl rfl (by rw [BitVec.add_assoc]; rfl) run.stack run.thread
    (b.kept.frame.held.high b.kept.frame.held.read (show 96 + 32 ≤ 160 by decide))
    (b.kept.frame.clear (.inl (by decide)) (show 96 + 32 ≤ 160 by decide)
      (show 8 + 32 ≤ 160 by decide)) (of_decide_eq_true rfl) (.inl (by decide)))
    fun u ⟨run, keep, b'⟩ => ?_
  rw [TagHash.quad_congr (Taproot.quad_words fun f mem =>
    b.kept.holds f (.tail _ (List.mem_append_left _ mem)))] at b'
  have text := code.now b'.kept.frame
  dsimp only at text keep b'
  refine from_pc (a := here + 230#64) (run.pc.trans (by decide)) ?_
  rv_step text run [slot% b' 128 8 c]
  refine ⟨b'.kept.load 128 (by decide) rfl, _, .refl,
    b'.forget fun q mem => (List.mem_append.mp mem).elim (List.mem_append_left _)
      fun mem => List.mem_append_right _ (.tail _ mem),
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, ?_⟩
  exact ⟨keep 10 (by decide) (by decide) (by decide), rfl,
    keep 12 (by decide) (by decide) (by decide), keep 13 (by decide) (by decide) (by decide),
    keep 14 (by decide) (by decide) (by decide), keep 15 (by decide) (by decide) (by decide),
    keep 16 (by decide) (by decide) (by decide)⟩

/-- After Exists, a nonzero low byte makes the method return 1 to its caller,
with the memory unchanged. -/
theorem found (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64SigCacheCheck))
    (known : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) (run : Runs (here + 236) sp g s)
    (hit : s.regs 10 &&& 0xff ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 10 = 1 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨home, access⟩ := b.kept.saved (link := link) known
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using hit)]
  refine from_pc (a := here + 396#64) rfl ?_
  rv_step text run [home, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- After Exists, a zero low byte makes the method call verifySigCheck with the
check. -/
theorem missed (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64SigCacheCheck))
    (known : (152, 8, a) ∈ l) (run : Runs (here + 236) sp g s) (miss : s.regs 10 &&& 0xff = 0) :
    CheckedArrives p s fun u => On l cost u.mem ∧
      Enters btcdRV64VerifySigCheckBase (here + 250) sp g u.mem u ∧ u.regs 10 = a := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have check : readLE s.mem (sp + 152) 8 = a := b.kept.holds (152, 8, a) known
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_right (by simpa using miss)]
  refine from_pc (a := here + 244#64) rfl ?_
  rv_step text run [check]
  exact ⟨b.kept.load 152 (by decide) rfl, _, .refl, b,
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩

/-- After verifySigCheck, a nonzero low byte makes the method call Add with the
same arguments as Exists. -/
theorem accepted (b : On (quad 96 w ++ saved sc a link) cost s.mem)
    (code : Linked p I start (here, btcdRV64SigCacheCheck)) (run : Runs (here + 250) sp g s)
    (record : Span (fun x => p.readable x ∧ I x) a 104) (aligned : a.toNat % 8 = 0)
    (holds : Segwit.Holds start a (asked k kn kc c cn cc)) (good : s.regs 10 &&& 0xff ≠ 0) :
    CheckedArrives p s fun u =>
      On (quad 8 w ++ (quad 96 w ++ saved sc a link)) cost u.mem ∧
      Enters btcdRV64SigCacheAddBase (here + 372) sp g u.mem u ∧ u.regs 10 = sc ∧
      u.regs 11 = c ∧ u.regs 12 = cn ∧ u.regs 13 = cc ∧ u.regs 14 = k ∧ u.regs 15 = kn ∧
      u.regs 16 = kc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have loop := code.part (sub := ByteLoop.fromLocal) 294 (by decide) (by decide)
    (by decide +kernel)
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_right (by simpa using good)]
  refine from_pc (a := here + 258#64) rfl ?_
  rv_step text 294 run [slot% b 152 8 a, ask% b record holds 56 c,
    ask% b record holds 64 cn, ask% b record holds 72 cc,
    ask% b record holds 8 k, ask% b record holds 16 kn,
    ask% b record holds 24 kc]
  refine ⟨b.kept.load 152 (by decide) rfl, may record aligned 56 (by decide) rfl,
    may record aligned 64 (by decide) rfl, may record aligned 72 (by decide) rfl,
    may record aligned 8 (by decide) rfl, may record aligned 16 (by decide) rfl,
    may record aligned 24 (by decide) rfl, ?_⟩
  refine from_pc (a := here + word 294) rfl ?_
  refine CheckedArrives.next (b.loop (off := 8) (src := sp + word 96) loop
    (ByteLoop.roundLocal loop.1) rfl rfl (by rw [BitVec.add_assoc]; rfl) run.stack run.thread
    (b.kept.frame.held.high b.kept.frame.held.read (show 96 + 32 ≤ 160 by decide))
    (b.kept.frame.clear (.inl (by decide)) (show 96 + 32 ≤ 160 by decide)
      (show 8 + 32 ≤ 160 by decide)) (of_decide_eq_true rfl) (.inl (by decide)))
    fun u ⟨run, keep, b'⟩ => ?_
  rw [TagHash.quad_congr (Taproot.quad_words fun f mem =>
    b.kept.holds f (List.mem_append_left _ mem))] at b'
  have text := code.now b'.kept.frame
  dsimp only at text keep b'
  refine from_pc (a := here + 366#64) (run.pc.trans (by decide)) ?_
  rv_step text run [slot% b' 144 8 sc]
  exact ⟨b'.kept.load 144 (by decide) rfl, _, .refl, b',
    ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl,
    keep 11 (by decide) (by decide) (by decide), keep 12 (by decide) (by decide) (by decide),
    keep 13 (by decide) (by decide) (by decide), keep 14 (by decide) (by decide) (by decide),
    keep 15 (by decide) (by decide) (by decide), keep 16 (by decide) (by decide) (by decide)⟩

/-- After verifySigCheck, a zero low byte makes the method return 0 to its
caller, with the memory unchanged. -/
theorem rejected (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64SigCacheCheck))
    (known : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) (run : Runs (here + 250) sp g s)
    (bad : s.regs 10 &&& 0xff = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 10 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨home, access⟩ := b.kept.saved (link := link) known
  refine from_pc run.pc ?_
  rv_step text run []
  rw [ite_eq_left (by simpa using bad)]
  refine from_pc (a := here + 384#64) rfl ?_
  rv_step text run [home, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- After Add the method returns 1 to its caller, with the memory unchanged. -/
theorem added (b : On l cost s.mem) (code : Linked p I start (here, btcdRV64SigCacheCheck))
    (known : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) (run : Runs (here + 372) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 136) g u ∧ u.regs 10 = 1 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨home, access⟩ := b.kept.saved (link := link) known
  refine from_pc run.pc ?_
  rv_step text run [home, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.SigCache

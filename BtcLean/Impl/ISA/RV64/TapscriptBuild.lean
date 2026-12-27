import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.TapscriptClear
import BtcLean.Impl.ISA.TapscriptMade

/-!
  # The constructor of a tapscript signature verifier in btcd on RV64

  newBaseTapscriptSigVerifier calls the constructor of the Taproot verifier only
  for a public key of 32 bytes. It passes the fields of the script engine. Every
  other key has an unknown type, and the result says so.

  Checked claims:
  * The call passes the transaction, the index, the spent outputs, the caches and
    the annex of the engine.
  * The result holds a copy of all words of the new record and the engine.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {S sp g link vm o x y sc : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The argument registers keep the values `r`. -/
def KeepsInputs (r r' : Nat → Word) : Prop := ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], r' k = r k

/-- The prologue saves two arguments and starts the first loop. -/
theorem makerEnter (code : Linked p I start makerText)
    (h : GoLocals writerAssert p H ⟨S, D, 352⟩ g I start start [(8, 344)] [] 0 s.mem)
    (deep : 256 ≤ D) (pc : s.pc = maker) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InMaker p H (S - word 136) g (D - 136) I start start (maker + 70)
        (early link (s.regs 10) (s.regs 13)) 0 u ∧ KeepsInputs s.regs u.regs ∧
        u.regs 5 = S - word 136 + word 144 ∧ u.regs 6 = S - word 136 + word 400 := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 136, D - 136, 488⟩ g I start start makerArea []
      0 s.mem := h.deeper (k := 136) (by dsimp only; omega) rfl
  have base : S + -136 = S - word 136 := (BitVec.sub_eq_add_neg _ _).symm
  have below : (S + -8).toNat = S.toNat - 8 := by
    rw [show S + -8 = S - word 8 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 432 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 456 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_until text ex 70
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, fun k mem => ?_, rfl, ?_⟩
  · have ne := (by decide : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 2) k
      mem
    simp [Btcd.RiscV.put, ne]
  rfl

/-- After the first loop the constructor tests the length `n` of the key. -/
theorem makerTest (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 110) (early link x y) cost s)
    (at_ : s.regs 5 = sp + word 400) {n : Nat} (size : s.regs 11 = word n) (small : n < 2 ^ 64) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first (if n = 32 then maker + 134 else maker + 520)
        (early link x y) cost u ∧ KeepsInputs s.regs u.regs := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_clear_step seat text ex code at_ 400
  rv_clear_step seat text ex code at_ 408
  rv_clear_step seat text ex code at_ 416
  rv_clear_step seat text ex code at_ 424
  rv_window text ex
  simp only [size]
  have eq : (word n + -32 != 0) = decide (n ≠ 32) := by
    have key : word n + -32 = 0 ↔ n = 32 := by
      constructor
      · intro zero
        have at_ : word n = word 32 := by
          simp only [word] at zero ⊢
          bv_decide
        have := congrArg BitVec.toNat at_
        simp only [word, BitVec.toNat_ofNat] at this
        omega
      rintro rfl
      decide
    simp only [bne, beq_eq_decide, key, decide_not]
  rw [eq]
  have keep (w : Word) : KeepsInputs s.regs (Btcd.RiscV.put s.regs 5 w) := fun k mem => by
    have ne := (by decide : ∀ k ∈ [10, 11, 12, 13, 14, 15, 16], k ≠ 5) k mem
    simp [Btcd.RiscV.put, ne]
  by_cases same : n = 32
  · rw [ite_eq_right (by simpa using same), ite_eq_left same]
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, keep _⟩
  rw [ite_eq_left (by simpa using same), ite_eq_right same]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, keep _⟩

/-- The context of the script path in the engine at `vm`. -/
abbrev engineContext (m : Memory) (vm : Word) : Word := readLE m (vm + 424) 8

/-- The registers of the call of the constructor of the Taproot verifier. -/
structure MakerPasses (m : Memory) (vm : Word) (r r' : Nat → Word) : Prop where
  /-- The key and the signature. -/
  slices : ∀ k ∈ [10, 11, 12, 13, 14, 15], r' k = r k
  /-- The transaction lies inside the engine. -/
  tx : r' 16 = vm + 8
  /-- The index of the input. -/
  index : r' 17 = readLE m (vm + 72) 8
  /-- The spent outputs. -/
  prevs : r' 8 = readLE m (vm + 104) 8
  /-- Their number. -/
  count : r' 9 = readLE m (vm + 112) 8
  /-- The signature cache. -/
  cache : r' 19 = readLE m (vm + 88) 8
  /-- The cached hashes. -/
  hashes : r' 20 = readLE m (vm + 96) 8
  /-- The slice of the annex. -/
  annex : r' 21 = readLE m (engineContext m vm) 8 ∧ r' 22 = readLE m (engineContext m vm + 8) 8 ∧
    r' 23 = readLE m (engineContext m vm + 16) 8

/-- The constructor loads the fields of the engine and calls the constructor of
the Taproot verifier. -/
theorem makerCall (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 134) (early link x y) cost s)
    (engine : EngineAt (fun x => p.readable x ∧ I x) start vm annex ext sc)
    (arg : s.regs 16 = vm) :
    CheckedArrives p s fun u =>
      InMaker p H sp g depth I start first build (late link vm) cost u ∧
        u.regs 1 = maker + 186 ∧ MakerPasses start vm s.regs u.regs := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  obtain ⟨block, -, leaf⟩ := engine
  have align := leaf.2.1
  have context : LeafContext _ start (engineContext start vm) annex ext := leaf.2.2
  obtain ⟨x', known⟩ : ∃ x', x' = engineContext start vm := ⟨_, rfl⟩
  have part (off : Nat) (fits : 72 ≤ off ∧ off + 8 ≤ 128) (even : off % 8 = 0) :
      DataAccess p.readable (vm + word off) 8 ∧ Span I (vm + word off) 8 := by
    have inner := block.field (off - 72) 8 (by omega)
    rw [BitVec.add_assoc, show (72 : Word) + word (off - 72) = word (72 + (off - 72)) from
      (BitVec.ofNat_add 72 _).symm, Nat.add_sub_cancel' fits.1] at inner
    refine ⟨⟨?_, inner.mono fun _ h => h.1⟩, inner.mono fun _ h => h.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [← known] at context
  have inner := fun off fits even =>
    field context.span context.aligned off 8 fits (.inr rfl) even
  have head := inner 0 (by decide) rfl
  rw [show x' + word 0 = x' from BitVec.add_zero _] at head
  have link_ : DataAccess p.readable (vm + 424) 8 := by
    refine ⟨?_, leaf.1.mono fun _ h => h.1⟩
    rw [BitVec.toNat_add]
    change (vm.toNat + 424) % 2 ^ 64 % 8 = 0
    omega
  rv_window text ex
  simp only [h.stack, arg]
  refine put seat code 480 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have f := seat.frame
  rv_window text ex
  simp only [arg,
    show readLE m0 (vm + 72) 8 = _ from f.read (part 72 (by decide) rfl).2,
    show readLE m0 (vm + 104) 8 = _ from f.read (part 104 (by decide) rfl).2,
    show readLE m0 (vm + 112) 8 = _ from f.read (part 112 (by decide) rfl).2,
    show readLE m0 (vm + 120) 8 = _ from f.read (part 120 (by decide) rfl).2,
    show readLE m0 (vm + 88) 8 = _ from f.read (part 88 (by decide) rfl).2,
    show readLE m0 (vm + 96) 8 = _ from f.read (part 96 (by decide) rfl).2,
    show readLE m0 (vm + 424) 8 = x' from (f.read (leaf.1.mono fun _ h => h.2)).trans known.symm,
    show readLE m0 x' 8 = _ from f.read head.2,
    show readLE m0 (x' + 8) 8 = _ from f.read (inner 8 (by decide) rfl).2,
    show readLE m0 (x' + 16) 8 = _ from f.read (inner 16 (by decide) rfl).2]
  refine ⟨(part 72 (by decide) rfl).1, (part 104 (by decide) rfl).1, (part 112 (by decide) rfl).1,
    (part 120 (by decide) rfl).1, (part 88 (by decide) rfl).1, (part 96 (by decide) rfl).1, link_,
    head.1, (inner 8 (by decide) rfl).1, (inner 16 (by decide) rfl).1, _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun f mem => ?_⟩,
    by change _ + _ = _; decide, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  subst known
  exact {
    slices := fun k mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    tx := rfl
    index := rfl
    prevs := rfl
    count := rfl
    cache := rfl
    hashes := rfl
    annex := ⟨rfl, rfl, rfl⟩ }

/-- The registers at the start of a loop. -/
def Starts (sp : Word) (r : Nat → Word) : Prop := r 5 = sp + word 144 ∧ r 6 = sp + word 400

/-- An error of the parse step leads to the second loop. -/
theorem makerFail (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 186) l cost s) (error : s.regs 11 ≠ 0) :
    CheckedArrives p s fun u => InMaker p H sp g depth I start first (maker + 198) l cost u ∧
      Starts sp u.regs ∧ u.regs 11 = s.regs 11 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by simpa using error)]
  rv_until text ex 198
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨rfl, by
    simp [Btcd.RiscV.put, word]⟩, rfl⟩

/-- A new record leads to the third loop. -/
theorem makerGood (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 186) l cost s) (good : s.regs 11 = 0) :
    CheckedArrives p s fun u => InMaker p H sp g depth I start first (maker + 276) l cost u ∧
      Starts sp u.regs ∧ u.regs 10 = s.regs 10 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by simpa using good)]
  rv_until text ex 276
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, ⟨rfl, by
    simp [Btcd.RiscV.put, word]⟩, rfl⟩

/-- The constructor returns to its caller. -/
def MakerLeaves (sp g link : Word) (t : State) : Prop :=
  t.pc = link ∧ t.regs 2 = sp + 136 ∧ t.regs 27 = g

/-- The constructor returns the error. -/
theorem makerRefuse (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 238) [(0, 8, link)] cost s)
    (at_ : s.regs 5 = sp + word 400) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => MakerLeaves sp g link u ∧ u.regs 10 = s.regs 11 ∧
      GoLocals writerAssert p H ⟨sp, depth, 488⟩ g I start first makerArea [] cost u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  obtain ⟨get, -⟩ := h.linkGet (.head _) (by decide)
  rv_clear_step seat text ex code at_ 400
  rv_clear_step seat text ex code at_ 408
  rv_clear_step seat text ex code at_ 416
  rv_clear_step seat text ex code at_ 424
  have back := seat.holds (0, 8, link) (.head _)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at back
  dsimp only at back
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread⟩, trivial, seat.forget (List.forall_mem_nil _)⟩

/-- A key of another length has an unknown type. -/
theorem makerUnknown (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 520) (early link x y) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => MakerLeaves sp g link u ∧ u.regs 10 = 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 488⟩ g I start first makerArea [(144, 1, 4)] cost
        u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  dsimp only at text ex
  obtain ⟨get, -⟩ := h.linkGet (by field_mem) (by decide)
  rv_window text ex
  simp only [h.stack]
  refine put (x := 4) seat code 144 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  have back := seat.holds (0, 8, link) (by field_mem)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at back
  dsimp only at back
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread⟩, trivial,
    seat.forget fun _ mem => List.mem_singleton.mp mem ▸ .head _⟩

/-- A move from offset `i` of the record to offset `d` of the frame. -/
local macro "copy_step " seat:ident text:ident ex:ident code:ident at_:ident to_:ident read:ident
    same:ident o:ident i:num d:num m:ident : tactic =>
  `(tactic|
    (rv_window $text $ex
     simp only [$at_:ident, $to_:ident]
     have value : readLE $m ($o + $i) 8 = _ := $same $seat $i (by decide)
     rw [value]
     refine ⟨$read $i (by decide) rfl, putAt $seat $code $d (by simp only [word]; try bv_decide)
       (of_decide_eq_true rfl) (by decide) (by decide) fun $m $seat $text => ?_⟩))

/-- The first `n` words of a new record at `o`, at offset 264 of the frame. -/
def recorded (m : Memory) (o : Word) (n : Nat) : Fields :=
  (List.range n).map fun i => (264 + 8 * i, 8, readLE m (o + word (8 * i)) 8)

/-- The constructor writes the kind and copies the first half of the record. -/
theorem copyLow (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 316) (late link vm) 0 s)
    (at_ : s.regs 5 = sp + word 400) (a : s.regs 10 = o) (align : o.toNat % 8 = 0)
    (own : GoOwned p H ⟨sp, depth, 488⟩ I o 160 first)
    (base : GoFrame p H ⟨sp, depth, 488⟩ g I start first) :
    CheckedArrives p s fun u => InMaker p H sp g depth I start first (maker + 422)
      ((144, 1, 3) :: late link vm ++ recorded first o 10) 0 u ∧
      u.regs 6 = sp + 264 ∧ u.regs 10 = o := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  have same {m : Memory} {l : Fields} (seat : GoLocals writerAssert p H ⟨sp, depth, 488⟩ g I start
      first makerArea l 0 m) (k : Nat) (fits : k + 8 ≤ 160) :
      readLE m (o + word k) 8 = readLE first (o + word k) 8 :=
    seat.effect.read (own.safe.field k 8 fits)
      ((own.parts (rs := makerArea) base (of_decide_eq_true rfl)).field k 8 fits)
  have read (k : Nat) (fits : k + 8 ≤ 160) (even : k % 8 = 0) :
      DataAccess p.readable (o + word k) 8 := by
    refine ⟨?_, own.read.field k 8 fits⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  dsimp only at text ex
  rv_clear_step seat text ex code at_ 400
  rv_clear_step seat text ex code at_ 408
  rv_clear_step seat text ex code at_ 416
  rv_clear_step seat text ex code at_ 424
  rv_window text ex
  simp only [h.stack]
  refine put (x := 3) seat code 144 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => by simp [readLE, storeLE]) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, a]
  have value : readLE m0 o 8 = readLE first (o + word 0) 8 :=
    (congrArg (readLE m0 · 8) (BitVec.add_zero o).symm).trans (same seat 0 (by decide))
  rw [value]
  refine ⟨by simpa [word] using read 0 (by decide) rfl, putAt seat code 264 rfl
    (of_decide_eq_true rfl) (by decide) (by decide) fun m0 seat text => ?_⟩
  copy_step seat text ex code a a read same o 8 272 m0
  copy_step seat text ex code a a read same o 16 280 m0
  copy_step seat text ex code a a read same o 24 288 m0
  copy_step seat text ex code a a read same o 32 296 m0
  copy_step seat text ex code a a read same o 40 304 m0
  copy_step seat text ex code a a read same o 48 312 m0
  copy_step seat text ex code a a read same o 56 320 m0
  copy_step seat text ex code a a read same o 64 328 m0
  copy_step seat text ex code a a read same o 72 336 m0
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget fun f mem => by
    simp only [recorded, List.range, List.range.loop, List.map, List.cons_append,
      List.nil_append, List.mem_cons] at mem ⊢
    tauto⟩, rfl, a⟩

/-- The words of the second half in the order of the stores. -/
private def upper (m : Memory) (o : Word) : Fields :=
  [19, 18, 17, 16, 15, 14, 13, 12, 11, 10].map fun i =>
    (264 + 8 * i, 8, readLE m (o + word (8 * i)) 8)

/-- The two halves are the whole record. -/
private theorem halves : ∀ f ∈ (144, 1, 3) :: (424, 8, vm) :: recorded start o 20,
    f ∈ (424, 8, vm) ::
      (upper start o ++ ((144, 1, 3) :: late link vm ++ recorded start o 10)) := by
  intro f mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .tail _ (List.mem_append_right _ (.head _))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  obtain ⟨i, small, rfl⟩ := List.mem_map.mp mem
  refine .tail _ ?_
  rcases Nat.lt_or_ge i 10 with low | high
  · exact List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr low)))
  refine List.mem_append_left _ (List.mem_map_of_mem (f := fun i =>
    (264 + 8 * i, 8, readLE start (o + word (8 * i)) 8)) ?_)
  have small := List.mem_range.mp small
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The constructor copies the second half of the record and the engine. -/
theorem copyHigh (code : Linked p I start makerText)
    (h : InMaker p H sp g depth I start first (maker + 422)
      ((144, 1, 3) :: late link vm ++ recorded first o 10) 0 s)
    (at_ : s.regs 6 = sp + 264) (a : s.regs 10 = o) (align : o.toNat % 8 = 0)
    (own : GoOwned p H ⟨sp, depth, 488⟩ I o 160 first)
    (base : GoFrame p H ⟨sp, depth, 488⟩ g I start first) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => MakerLeaves sp g link u ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      GoLocals writerAssert p H ⟨sp, depth, 488⟩ g I start first makerArea
        ((144, 1, 3) :: (424, 8, vm) :: recorded first o 20) 0 u.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals
  have same {m : Memory} {l : Fields} (seat : GoLocals writerAssert p H ⟨sp, depth, 488⟩ g I start
      first makerArea l 0 m) (k : Nat) (fits : k + 8 ≤ 160) :
      readLE m (o + word k) 8 = readLE first (o + word k) 8 :=
    seat.effect.read (own.safe.field k 8 fits)
      ((own.parts (rs := makerArea) base (of_decide_eq_true rfl)).field k 8 fits)
  have read (k : Nat) (fits : k + 8 ≤ 160) (even : k % 8 = 0) :
      DataAccess p.readable (o + word k) 8 := by
    refine ⟨?_, own.read.field k 8 fits⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨get, -⟩ := h.linkGet (link := link) (by
    simp only [List.cons_append, List.mem_cons]; tauto) (by decide)
  obtain ⟨m0, stored⟩ : ∃ m0, m0 = s.mem := ⟨_, rfl⟩
  rw [← stored] at seat text ⊢
  dsimp only at text ex
  copy_step seat text ex code a at_ read same o 80 344 m0
  copy_step seat text ex code a at_ read same o 88 352 m0
  copy_step seat text ex code a at_ read same o 96 360 m0
  copy_step seat text ex code a at_ read same o 104 368 m0
  copy_step seat text ex code a at_ read same o 112 376 m0
  copy_step seat text ex code a at_ read same o 120 384 m0
  copy_step seat text ex code a at_ read same o 128 392 m0
  copy_step seat text ex code a at_ read same o 136 400 m0
  copy_step seat text ex code a at_ read same o 144 408 m0
  copy_step seat text ex code a at_ read same o 152 416 m0
  have saved : DataAccess p.readable (sp + 480) 8 := h.get (by decide)
  rv_window text ex
  simp only [h.stack, show readLE m0 (sp + 480) 8 = vm from
    seat.holds (480, 8, vm) (by simp only [List.cons_append, List.mem_cons]; tauto)]
  refine ⟨saved, put (x := vm) seat code 424 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have back := seat.holds (0, 8, link) (by simp only [List.cons_append, List.mem_cons]; tauto)
  rw [show sp + word 0 = sp from BitVec.add_zero _] at back
  dsimp only at back
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread⟩, trivial, trivial, seat.forget halves⟩

end BtcLean.Impl.ISA.RV64.Taproot

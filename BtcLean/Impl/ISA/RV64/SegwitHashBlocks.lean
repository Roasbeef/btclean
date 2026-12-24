import BtcLean.Impl.ISA.RV64.ExecuteWireDigestRun
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.SegwitEnv
import BtcLean.Impl.ISA.RV64.SegwitFrame

/-!
  # The blocks of calcWitnessSignatureHashRaw on RV64

  The function compares the index with the number of inputs, asks for the
  object of the result and builds the closure of the serializer. After
  DoubleHashRaw it copies the hash to the object and returns it as a slice.

  Checked claims:
  * The closure captures the eight arguments at the offsets that the
    serializer reads.
-/

namespace BtcLean.Impl.ISA.RV64.SegwitHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Segwit (Fields Holds Avoid Args)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64WitnessSignatureHashBase

/-- The words that the entry saves. -/
def args (link : Word) (v : Args) : Fields :=
  [(0, 8, link), (136, 8, v.script), (144, 8, v.size), (152, 8, v.cap), (160, 8, v.hashes),
    (168, 4, v.hashType.toBitVec.zeroExtend 64), (176, 8, v.tx), (184, 8, v.index),
    (192, 8, v.amount)]

/-- The argument registers hold the values. -/
def Passes (v : Args) (r : Nat → Word) : Prop :=
  r 10 = v.script ∧ r 11 = v.size ∧ r 12 = v.cap ∧ r 13 = v.hashes ∧
    r 14 = v.hashType.toBitVec.zeroExtend 64 ∧ r 15 = v.tx ∧ r 16 = v.index ∧ r 17 = v.amount

variable {p : Permissions} {H : GoHeap} {sp g link q : Word} {depth cost : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {r : Nat → Word} {v : Args}

private theorem eight (w : Word) (off : Nat) (q : Memory) :
    readLE (storeLE 8 q (sp + word off) w) (sp + word off) 8 = w := Scan.read_eight _ _ _

/-- The function stores a word and continues with its mapped code. -/
private theorem keep {pc w x : Word} {post : State → Prop}
    (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash)) (off k : Nat)
    (avoid : Avoid l [(off, k)]) (fits : off + k ≤ 128 ∨ 136 ≤ off ∧ off + k ≤ 200)
    (slot : Slot 200 (word off) k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Kept p H sp g depth I start first ((off, k, x) :: l) cost q →
      Mapped here btcdRV64WitnessSignatureHash q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post :=
  h.put off k avoid fits slot value fun q h => run q h (code.now h.frame)

/-- The function saves its arguments and asks for the object of the result. -/
theorem enter (h : Kept p H sp g depth I start first [] cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash))
    (stack : r 2 = sp + 128) (thread : r 27 = g) (passes : Passes v r)
    (guard : (readLE m (g + 16) 8).toNat < (sp + 128).toNat)
    (count : DataAccess p.readable (v.tx + 16) 8 ∧ Span I (v.tx + 16) 8)
    (inside : v.index.toInt ≤ (readLE start (v.tx + 16) 8 + -1).toInt) :
    CheckedArrives p ⟨here, r, m⟩ (fun u =>
      (u.pc = btcdRV64NewObjectTrampolineBase ∧ u.regs 1 = here + 128 ∧ u.regs 2 = sp ∧
        u.regs 27 = g ∧ u.regs 10 = GoType.hash.base) ∧
      Kept p H sp g depth I start first (args (r 1) v) cost u.mem) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  obtain ⟨p10, p11, p12, p13, p14, p15, p16, p17⟩ := passes
  rw [show here = here + 0#64 from (BitVec.add_zero _).symm]
  rv_window text ex
  rw [stack, thread]
  refine ⟨⟨h.frame.guard.1, h.frame.guard.2.1⟩, ?_⟩
  have taken : (if decide ((readLE m (g + 16) 8).toNat < (sp + 128).toNat) = true then
      here + 50#64 else here + 8#64) = here + 50#64 := ite_eq_left (decide_eq_true guard)
  rw [taken]
  rv_window text ex
  rw [stack]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg]
  have base : r 2 + -128 = sp := by
    rw [stack, BitVec.add_assoc]
    exact BitVec.add_zero _
  have zero : sp + word 0 = sp := BitVec.add_zero _
  refine keep h code 0 8 (by decide) (by decide) (by decide) (eight (r 1) _) fun q0 h _ => ?_
  have h := h.forget (l' := []) fun _ mem => by cases mem
  have text := code.now h.frame
  dsimp only at text
  rv_window text ex
  rw [base]
  refine Eq.mp (congrArg (fun a => DataAccess p.writable a 8 ∧
    CheckedArrives p ⟨_, _, storeLE 8 q0 a (r 1)⟩ _) zero) (keep h code 0 8 (by decide) (by decide)
    (by decide) (eight (r 1) _) fun q0 h text => ?_)
  rv_window text ex
  refine keep h code 136 8 (of_decide_eq_true rfl) (by decide) (by decide) (eight _ _)
    fun q0 h text => ?_
  rv_window text ex
  rw [p15, p16, h.frame.read count.2]
  refine ⟨count.1, ?_⟩
  have more : (if decide (v.index.toInt ≤ (readLE start (v.tx + 16) 8 + -1).toInt) = true then
      here + 100#64 else here + 70#64) = here + 100#64 := ite_eq_left (decide_eq_true inside)
  rw [more]
  rv_window text ex
  refine keep h code 160 8 (x := v.hashes) (of_decide_eq_true rfl) (by decide) (by decide)
    (by rw [p13]; exact eight _ _) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 168 4 (x := v.hashType.toBitVec.zeroExtend 64) (of_decide_eq_true rfl)
    (by decide) (by decide)
    (by
      intro q
      refine (slot_four _ _ _).trans ?_
      rw [p14]
      bv_decide) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 176 8 (x := v.tx) (of_decide_eq_true rfl) (by decide) (by decide)
    (by first | exact eight _ _ | (rw [p15]; exact eight _ _)) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 184 8 (x := v.index) (of_decide_eq_true rfl) (by decide) (by decide)
    (by first | exact eight _ _ | (rw [p16]; exact eight _ _)) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 192 8 (x := v.amount) (of_decide_eq_true rfl) (by decide) (by decide)
    (by rw [p17]; exact eight _ _) fun q0 h text => ?_
  have h := h.forget (l' := [(192, 8, v.amount), (184, 8, v.index), (176, 8, v.tx),
    (168, 4, v.hashType.toBitVec.zeroExtend 64), (160, 8, v.hashes), (0, 8, r 1)]) fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> field_mem
  rv_window text ex
  refine keep h code 136 8 (x := v.script) (of_decide_eq_true rfl) (by decide) (by decide)
    (by rw [p10]; exact eight _ _) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 144 8 (x := v.size) (of_decide_eq_true rfl) (by decide) (by decide)
    (by rw [p11]; exact eight _ _) fun q0 h text => ?_
  rv_window text ex
  refine keep h code 152 8 (x := v.cap) (of_decide_eq_true rfl) (by decide) (by decide)
    (by rw [p12]; exact eight _ _) fun q0 h text => ?_
  rv_window text ex
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, zero, thread,
    (by decide : here + (2162804#64 + -76) = _)⟩, h.forget fun q mem => ?_⟩
  simp only [args, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> field_mem

/-- The function clears a word that no known field uses. -/
private theorem blank {pc : Word} {post : State → Prop}
    (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash)) (off : Nat)
    (avoid : Avoid l [(off, 8)]) (fits : off + 8 ≤ 128 ∨ 136 ≤ off ∧ off + 8 ≤ 200)
    (slot : Slot 200 (word off) 8)
    (run : ∀ q, Kept p H sp g depth I start first l cost q →
      Mapped here btcdRV64WitnessSignatureHash q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 m (sp + word off) 0⟩ post :=
  keep h code off 8 avoid fits slot (eight 0 _) fun q h => run q (h.forget fun _ mem => .tail _ mem)

private theorem low_half (v : Args) : v.hashType.toBitVec.zeroExtend 64 &&& 0xffffffff =
    v.hashType.toBitVec.zeroExtend 64 := by bv_decide

/-- The closure of the serializer in the frame. -/
def closure (v : Args) : Fields :=
  [(48, 8, Segwit.here), (56, 8, v.tx), (64, 4, v.hashType.toBitVec.zeroExtend 64),
    (72, 8, v.hashes), (80, 8, v.index), (88, 8, v.script), (96, 8, v.size), (104, 8, v.cap),
    (112, 8, v.amount)]

/-- The function saves the object, builds the closure and calls DoubleHashRaw. -/
theorem build (h : Kept p H sp g depth I start first (args link v) cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 128, r, m⟩ (fun u =>
      (u.pc = btcdRV64DoubleHashRawBase ∧ u.regs 1 = here + 216 ∧ u.regs 2 = sp ∧
        u.regs 27 = g ∧ u.regs 10 = sp + 48) ∧
      Kept p H sp g depth I start first ((0, 8, link) :: (120, 8, r 10) :: closure v) cost
        u.mem) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  rv_window text ex
  rw [stack]
  refine keep h code 120 8 (of_decide_eq_true rfl) (by decide) (by decide) (eight _ _)
    fun q0 h text => ?_
  rv_window text ex
  rw [stack]
  refine blank h code 48 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 56 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 64 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 72 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 80 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 88 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 96 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 104 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  refine blank h code 112 (of_decide_eq_true rfl) (by decide) (by decide) fun q0 h text => ?_
  rv_window text ex
  simp only [stack]
  refine keep h code 48 8 (x := Segwit.here) (of_decide_eq_true rfl) (by decide) (by decide)
    (by exact fun q => (eight _ _ q).trans (by decide)) fun q0 h text => ?_
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 56 8 (x := v.tx)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (176, 8, v.tx) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 64 4 (x := v.hashType.toBitVec.zeroExtend 64)
    (of_decide_eq_true rfl) (by decide) (by decide) (fun q => (slot_four _ _ _).trans
      ((congrArg (· &&& 0xffffffff) (h.holds (168, 4, _) (by field_mem))).trans (low_half v)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 72 8 (x := v.hashes)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (160, 8, v.hashes) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 80 8 (x := v.index)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (184, 8, v.index) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 96 8 (x := v.size)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (144, 8, v.size) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 104 8 (x := v.cap)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (152, 8, v.cap) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 88 8 (x := v.script)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (136, 8, v.script) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine ⟨h.get (by decide), keep h code 112 8 (x := v.amount)
    (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (eight _ _ q).trans (h.holds (192, 8, v.amount) (by field_mem)))
    fun q0 h text => ?_⟩
  rv_window text ex
  refine ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    h.forget fun q mem => ?_⟩
  simp only [closure, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    field_mem

private def copySite := isa_region btcdRV64WitnessSignatureHash 226 72

/-- The function copies the hash to its object. -/
theorem copy {o : Word} (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash))
    (stack : r 2 = sp) (thread : r 27 = g) (cellAt : readLE m (sp + 120) 8 = o)
    (own : GoOwned p H ⟨sp, depth, 200⟩ I o 32 m) :
    CheckedArrives p ⟨here + 216, r, m⟩ (fun u =>
      u.pc = here + 298 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
        Core.Copy.Prefix m u.mem (sp + 8) o 32 32) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  have fits : 226 + 72 ≤ btcdRV64WitnessSignatureHash.size := by decide
  have eq : Execute.signerBytes = ISA.region btcdRV64WitnessSignatureHash 226 72 :=
    (by decide : Execute.signerBytes = copySite.val).trans copySite.property
  have start' : CheckedArrives p ⟨here + 216, r, m⟩ (fun u => u.pc = here + word 226 ∧
      u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 6 = sp + 8 + word 32 ∧ u.regs 7 = sp + 8 ∧
      u.regs 10 = o ∧ u.mem = m) := by
    rv_block text 226
    simp only [stack, cellAt]
    exact ⟨h.get (by decide), _, .refl, rfl, stack, thread, rfl, rfl, rfl, rfl⟩
  obtain ⟨u, path, upc, u2, u27, u6, u7, u10, um⟩ := start'
  have loops : Execute.DigestMoves (here + word 226) Execute.signerBytes 7 10 :=
    ⟨Execute.signerEight, Execute.signerNext⟩
  have apart := codeAway own.write ex.2
  obtain ⟨t, more, tpc, t2, t27, copied⟩ := loops.run (s := u) (src := sp + 8) (dst := o)
    (by rw [eq, um]; exact region_mapped text 226 72)
    (by rw [eq]; exact ⟨by decide, region_span ex.2 fits⟩)
    (by rw [eq]; exact region_apart apart fits)
    (h.frame.held.high h.frame.held.read (off := 8) (by decide : 8 + 32 ≤ 200)) own.write
    (own.frame h.frame (off := 8) (l := 32) (by decide : 8 + 32 ≤ 200)).flip upc u6 u7 u10
  exact ⟨t, path.trans more, tpc.trans (by decide), t2.trans u2, t27.trans u27,
    by rwa [um] at copied⟩

/-- The function returns the object as a slice, and no error. -/
theorem leave {o : Word} (h : Kept p H sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHash))
    (stack : r 2 = sp) (thread : r 27 = g) (cellAt : readLE m (sp + 120) 8 = o)
    (linkAt : readLE m (sp + 0#64) 8 = link) (even : link &&& ~~~1 = link) :
    CheckedArrives p ⟨here + 298, r, m⟩ (fun u =>
      u.pc = link ∧ u.regs 2 = sp + 128 ∧ u.regs 27 = g ∧ u.regs 10 = o ∧ u.regs 11 = 32 ∧
        u.regs 12 = 32 ∧ u.regs 13 = 0 ∧ u.regs 14 = 0 ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, cellAt]
  rw [show sp + 0#64 = sp from BitVec.add_zero _] at linkAt
  have read := h.frame.load (off := 0) (by decide : 0 + 8 ≤ 200) (by decide)
  rw [show (StackArea.mk sp depth 200).sp + word 0 = sp from BitVec.add_zero _] at read
  exact ⟨h.get (by decide), read, by rw [linkAt]; exact even, trivial, thread, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.SegwitHash

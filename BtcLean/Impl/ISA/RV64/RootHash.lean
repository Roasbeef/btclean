import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's Merkle root on RV64

  tapscriptRootHash allocates an array of 32 bytes for its running hash. It
  starts with the leaf hash and then hashes in one node of the inclusion proof
  per round. The result is a slice of the array.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * The loop runs as long as the proof has another node.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def rootArea : List (Nat × Nat) := [(0, 112), (120, 56)]

/-- The linked address of the function. -/
abbrev root : Word := btcdRV64TapscriptRootHashBase

/-- The words that the function saves at its entry. -/
abbrev rootEntry (link kind : Word) (r : Nat → Word) : Fields :=
  [(128, 8, r 11), (136, 8, r 12), (144, 8, r 13), (152, 8, r 14), (160, 8, r 15), (168, 8, r 16),
    (120, 1, kind), (0, 8, link)]

/-- The words that the loop needs: the running hash is at `o`, and the proof
at `src` has `n` nodes. -/
abbrev rootFields (link o src cap n : Word) : Fields :=
  [(88, 8, n), (104, 8, o), (128, 8, src), (144, 8, cap), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InRoot := ReadyIn 176 rootArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src cap o : Word}
  {D depth e fee cost most i n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {r : Nat → Word}

/-- The prologue saves the arguments and asks for the array. -/
theorem rootEnter (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : GoLocals writerAssert p H ⟨S, D, 64⟩ g I start start [(8, 56)] [] 0 s.mem)
    (deep : 112 ≤ D) (pc : s.pc = root) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (kindAt : s.regs 10 &&& 0xff = kind) :
    CheckedArrives p s fun u =>
      InRoot p H (S - word 112) g (D - 112) I start start btcdRV64NewObjectTrampolineBase
        (rootEntry link kind s.regs) 0 u ∧ u.regs 1 = root + 84 ∧
        u.regs 10 = GoType.hash.base := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 112, D - 112, 176⟩ g I start start rootArea []
      0 s.mem := h.deeper (k := 112) deep rfl
  have base : S + -112 = S - word 112 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 120 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => (read_low q _ _).trans kindAt) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 152 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  refine put seat code 136 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_window text ex
  refine put seat code 128 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide⟩

/-- The function hashes the leaf. -/
theorem rootLeaf (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 84) (rootEntry link kind r) cost s)
    (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first btcdRV64TapLeafHashBase
        [(104, 8, o), (128, 8, r 11), (136, 8, r 12), (144, 8, r 13), (0, 8, link)] cost u ∧
        u.regs 1 = root + 100 ∧ u.regs 10 = kind ∧ u.regs 11 = r 14 ∧ u.regs 12 = r 15 ∧
        u.regs 13 = r 16 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, arg]
  refine put h.locals code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have more {q : Word} {k : Nat} (slot : Slot 176 q k) : DataAccess p.readable (sp + q) k :=
    seat.frame.get slot
  have a0 : readLE m0 (sp + 120) 1 = kind := seat.holds (120, 1, _) (by simp)
  have a1 : readLE m0 (sp + 152) 8 = r 14 := seat.holds (152, 8, _) (by simp)
  have a2 : readLE m0 (sp + 160) 8 = r 15 := seat.holds (160, 8, _) (by simp)
  have a3 : readLE m0 (sp + 168) 8 = r 16 := seat.holds (168, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, a2, a3]
  exact ⟨more (by decide), more (by decide), more (by decide), more (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩, by change _ + _ = _; decide,
    rfl, rfl, rfl, rfl⟩

/-- The function copies the leaf hash to the array. -/
theorem rootStore (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 100) l cost s) (at_ : (104, 8, o) ∈ l) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (root + 110) l cost u ∧ u.regs 10 = o ∧
        u.regs 7 = sp + word 8 ∧ u.regs 6 = sp + word 8 + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 104) 8 = o := h.know (104, 8, _) at_
  rv_until text ex 110
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl⟩

/-- The function counts the nodes of the proof. -/
theorem rootCount (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 110 + 72)
      [(104, 8, o), (128, 8, src), (136, 8, word (32 * n)), (144, 8, cap), (0, 8, link)] cost s)
    (small : 32 * n < 2 ^ 63) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (root + 312) (rootFields link o src cap (word n)) cost u ∧
        u.regs 5 = word n ∧ u.regs 6 = word 0 := by
  refine from_pc (h.pc.trans (by decide : root + 110 + 72 = root + 182)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 136) 8 = word (32 * n) := h.know (136, 8, _)
    (.tail _ (.tail _ (.head _)))
  have count : (word (32 * n) >>> 5 : Word) = word n := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rv_window text ex
  simp only [h.stack, a0, count]
  refine ⟨h.get (by decide), put h.locals code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨rfl, h.stack, h.thread, seat.forget (by
    intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto)⟩, rfl, rfl⟩

/-- A small number stays the same as a signed number. -/
theorem small_int {n : Nat} (small : n < 2 ^ 63) : (word n).toInt = n := by
  have num : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), num]

/-- With another node the function calls the branch hash. -/
theorem rootNode (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 312) (rootFields link o src cap (word n)) cost
      s) (counts : s.regs 5 = word n ∧ s.regs 6 = word i) (more : i < n)
    (small : 32 * n < 2 ^ 63) (room : 32 * n ≤ cap.toNat) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first btcdRV64TapBranchHashBase
        ((96, 8, word i) :: rootFields link o src cap (word n)) cost u ∧ u.regs 1 = root + 222 ∧
        u.regs 10 = o ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 ∧ u.regs 13 = src + word (32 * i) ∧
        u.regs 14 = 32 ∧ u.regs 15 = cap - word (32 * i) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift : (word i <<< 5 : Word) = word (32 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have a0 : readLE s.mem (sp + 144) 8 = cap := h.know (144, 8, _) (.tail _ (.tail _ (.tail _
    (.head _))))
  rv_window text ex
  simp only [counts]
  rw [ite_eq_right (by
    rw [decide_eq_true_iff, small_int (by omega), small_int (by omega)]
    omega)]
  rv_window text ex
  simp only [h.stack, counts, shift, a0]
  refine ⟨h.get (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [decide_eq_true_iff, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (32 * i % 2 ^ 64 + 32) % 2 ^ 64 ≤ _
    omega)]
  rv_window text ex
  simp only [h.stack, counts]
  refine put h.locals code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have a1 : readLE m0 (sp + 128) 8 = src := seat.holds (128, 8, _) (by simp)
  have a2 : readLE m0 (sp + 104) 8 = o := seat.holds (104, 8, _) (by simp)
  have slots {q : Word} {k : Nat} (slot : Slot 176 q k) : DataAccess p.readable (sp + q) k :=
    seat.frame.get slot
  rv_window text ex
  simp only [h.stack, a1, a2]
  exact ⟨slots (by decide), slots (by decide), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The function copies the branch hash to the array. -/
theorem rootKeep (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 222) l cost s) (at_ : (104, 8, o) ∈ l) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (root + 232) l cost u ∧ u.regs 10 = o ∧
        u.regs 7 = sp + word 8 ∧ u.regs 6 = sp + word 8 + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 104) 8 = o := h.know (104, 8, _) at_
  rv_until text ex 232
  simp only [h.stack, a0]
  exact ⟨h.get (by decide), _, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl⟩

/-- The function counts the node. -/
theorem rootNext (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 232 + 72)
      ((96, 8, word i) :: rootFields link o src cap (word n)) cost s) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (root + 312) (rootFields link o src cap (word n)) cost
        u ∧ u.regs 5 = word n ∧ u.regs 6 = word (i + 1) ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : root + 232 + 72 = root + 304)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = word i := h.know (96, 8, _) (.head _)
  have a1 : readLE s.mem (sp + 88) 8 = word n := h.know (88, 8, _) (.tail _ (.head _))
  rv_until text ex 312
  simp only [h.stack, a0, a1]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    (h.forget fun _ => .tail _).goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl,
    (BitVec.ofNat_add _ _).symm, rfl⟩

/-- After the last node the function returns the array as a slice. -/
theorem rootLeave (code : Linked p I start (root, btcdRV64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (root + 312) (rootFields link o src cap (word n)) cost
      s) (counts : s.regs 5 = word n ∧ s.regs 6 = word n) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 112 ∧ u.regs 27 = g ∧
      u.regs 10 = o ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 104) 8 = o := h.know (104, 8, _) (by simp)
  obtain ⟨get, cell⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  simp only [counts]
  rw [ite_eq_left (by simp)]
  rv_window text ex
  simp only [h.stack, a0, cell]
  exact ⟨h.get (by decide), get, even, trivial, h.thread, trivial, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot

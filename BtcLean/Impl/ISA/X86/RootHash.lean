import BtcLean.Impl.ISA.TaprootPath
import BtcLean.Impl.ISA.X86.GoMove
import BtcLean.Impl.ISA.X86.LeafHash

/-!
  # The blocks of btcd's Merkle root on x86-64

  tapscriptRootHash allocates an array for the running hash, stores the leaf
  hash in it, and then hashes in each node of the proof. It returns the array
  as a slice. The loop keeps the number of the node and the number of nodes in
  registers.

  Checked claims:
  * Each block sets the argument registers of the call that follows it.
  * For a proof of `n` nodes no slice operation of the loop can panic.
  * Two vector moves copy a hash from the frame to the array.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def rootArea : List (Nat × Nat) := [(0, 120), (120, 56)]

/-- The linked address of the function. -/
abbrev root : Word := btcdAMD64TapscriptRootHashBase

/-- The words that the function saves at its entry. -/
abbrev rootEntry (link kind : Word) (r : Nat → Word) : Fields :=
  [(128, 8, r 3), (136, 8, r 1), (144, 8, r 7), (152, 8, r 6), (160, 8, r 8), (168, 8, r 9),
    (120, 1, kind), (112, 8, link)]

/-- The words that the function needs after the leaf hash. -/
abbrev rootSaved (link o src len cap : Word) : Fields :=
  [(96, 8, o), (128, 8, src), (136, 8, len), (144, 8, cap), (112, 8, link)]

/-- The words that the loop needs: the running hash is at `o`, and the proof
at `src` has `n` nodes. -/
abbrev rootFields (link o src cap n : Word) : Fields :=
  [(80, 8, n), (96, 8, o), (128, 8, src), (144, 8, cap), (112, 8, link)]

/-- The state of the function in its frame. -/
abbrev InRoot := ReadyIn 176 rootArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link kind src cap o : Word}
  {D depth e fee cost most i n : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Fields} {r : Nat → Word}

/-- The prologue saves the arguments and asks for the array. -/
theorem rootEnter (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : GoLocals writerAssert p H ⟨S, D, 56⟩ g I start start [(0, 56)] [] 0 s.mem)
    (deep : 128 ≤ D) (call : Calls root link S g s) (kindAt : s.regs 0 &&& 0xff = kind) :
    CheckedArrives p s fun u =>
      InRoot p H (S - word 120) g (D - 120) I start start
        (Calls btcdAMD64NewObjectBase (root + 82) (S - word 120) g) (rootEntry link kind s.regs) 0
        u ∧ u.regs 0 = GoType.hash.base := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8).toNat = S.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have bp : S - 8 - 8 = S - word 120 + word 104 := by simp only [word]; bv_decide
  have base : S - word 120 + word 104 - 104 = S - word 120 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 120, D - 120, 176⟩ g I start start rootArea
      [(112, 8, link)] 0 s.mem := opened call h 120 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 104 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(112, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base]
  refine put user seat code 120 1 (of_decide_eq_true rfl) (by decide)
    (fun q => (read_low q _ _).trans kindAt) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 144 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 136 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 128 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked seat (by omega) (enters% run) (by decide), by change _ + _ = _; decide⟩

/-- The function hashes the leaf. -/
theorem rootLeaf (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 82) sp g) (rootEntry link kind r) cost s)
    (deep : 8 ≤ depth) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Calls btcdAMD64TapLeafHashBase (root + 121) sp g)
        (rootSaved link o (r 3) (r 1) (r 7)) cost u ∧ u.regs 0 = kind ∧ u.regs 3 = r 6 ∧
        u.regs 1 = r 8 ∧ u.regs 7 = r 9 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine put user h.locals code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have a0 : readLE m0 (sp + 120) 1 = kind := seat.holds (120, 1, _) (by field_mem)
  have a1 : readLE m0 (sp + 152) 8 = r 6 := seat.holds (152, 8, _) (by field_mem)
  have a2 : readLE m0 (sp + 160) 8 = r 8 := seat.holds (160, 8, _) (by field_mem)
  have a3 : readLE m0 (sp + 168) 8 = r 9 := seat.holds (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl, rfl⟩

/-- The state after two vector moves from the stack pointer to the array. -/
private theorem moveArray {m : Memory} (user : Canonical p)
    (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first rootArea l cost m)
    (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first m [(o, 32)]) :
    (Mapped root btcdAMD64TapscriptRootHash (halfMoved m sp o) ∧
      Mapped root btcdAMD64TapscriptRootHash (moved m sp o)) ∧
      GoLocals writerAssert p H ⟨sp, depth, 176⟩ g I start first rootArea l cost (moved m sp o) ∧
      GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first (moved m sp o) [(o, 32)] ∧
      ShaReply.argument (moved m sp o) o 32 = ShaReply.argument m sp 32 := by
  have owned := (own _ (List.mem_singleton_self _)).1
  have text := code.now h.frame
  have writes := (moved_bytes m sp o).1
  refine ⟨⟨halfMoved_code user owned text code.1, moved_code user owned text code.1⟩,
    h.object own writes, fun r one => ?_, (moved_bytes m sp o).2⟩
  obtain rfl := List.mem_singleton.mp one
  exact ⟨owned.after (owned.own (C := writerAssert) (List.mem_singleton_self _) writes).grown,
    (own _ one).2⟩

/-- The function copies the leaf hash to the array. -/
theorem rootStore (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 121) sp g) l cost s)
    (at_ : (96, 8, o) ∈ l) (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(o, 32)]) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Runs (root + 147) sp g) l cost u ∧ u.regs 0 = o ∧
        GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first u.mem [(o, 32)] ∧
        ShaReply.argument u.mem o 32 = ShaReply.argument s.mem sp 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = o := h.know (96, 8, _) at_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a0]
  have owned := (own _ (List.mem_singleton_self _)).1
  have access := move_access user h.locals.frame owned (by decide)
  have next := halfMoved_read h.locals.frame owned (by decide)
  obtain ⟨⟨half, text⟩, seat, own, bytes⟩ := moveArray user code h.locals own
  refine ⟨h.get user (by decide), access.1, access.2.1, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp o, _⟩ _
  x86_block half
  simp only [zeroAdd, next]
  refine ⟨access.2.2.1, access.2.2.2, ?_⟩
  change CheckedArrives p ⟨_, _, _, moved s.mem sp o, _⟩ _
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, rfl, own, bytes⟩

/-- The function counts the nodes of the proof. -/
theorem rootCount (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 147) sp g)
      (rootSaved link o src (word (32 * n)) cap) cost s) (small : 32 * n < 2 ^ 63) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Runs (root + 249) sp g)
        (rootFields link o src cap (word n)) cost u ∧ u.regs 0 = s.regs 0 ∧ u.regs 2 = word n ∧
        u.regs 3 = word 0 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 136) 8 = word (32 * n) := h.know (136, 8, _) (by field_mem)
  have count : (word (32 * n) >>> 5 : Word) = word n := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  x86_block text
  simp only [zeroAdd, run.stack, a0, count]
  refine ⟨h.get user (by decide), put user h.locals code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat.forget (by
      intro q mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto)⟩, rfl, rfl, rfl⟩

/-- The function copies the branch hash to the array. -/
theorem rootKeep (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 210) sp g) l cost s)
    (at_ : (96, 8, o) ∈ l) (own : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(o, 32)]) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Runs (root + 236) sp g) l cost u ∧ u.regs 0 = o ∧
        GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first u.mem [(o, 32)] ∧
        ShaReply.argument u.mem o 32 = ShaReply.argument s.mem sp 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = o := h.know (96, 8, _) at_
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a0]
  have owned := (own _ (List.mem_singleton_self _)).1
  have access := move_access user h.locals.frame owned (by decide)
  have next := halfMoved_read h.locals.frame owned (by decide)
  obtain ⟨⟨half, text⟩, seat, own, bytes⟩ := moveArray user code h.locals own
  refine ⟨h.get user (by decide), access.1, access.2.1, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp o, _⟩ _
  x86_block half
  simp only [zeroAdd, next]
  refine ⟨access.2.2.1, access.2.2.2, ?_⟩
  change CheckedArrives p ⟨_, _, _, moved s.mem sp o, _⟩ _
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, rfl, own, bytes⟩

/-- The function counts the node. -/
theorem rootNext (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 236) sp g)
      ((88, 8, word i) :: rootFields link o src cap (word n)) cost s) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Runs (root + 249) sp g)
        (rootFields link o src cap (word n)) cost u ∧ u.regs 0 = s.regs 0 ∧ u.regs 2 = word n ∧
        u.regs 3 = word (i + 1) ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 88) 8 = word i := h.know (88, 8, _) (.head _)
  have a1 : readLE s.mem (sp + 80) 8 = word n := h.know (80, 8, _) (.tail _ (.head _))
  x86_block text 249
  simp only [zeroAdd, run.stack, a0, a1]
  exact ⟨h.get user (by decide), h.get user (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
      h.locals.forget fun _ => .tail _⟩, rfl, rfl, (BitVec.ofNat_add _ _).symm, rfl⟩

/-- A small number stays the same as a signed number. -/
theorem small_int {n : Nat} (small : n < 2 ^ 63) : (word n).toInt = n := by
  have num : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), num]

/-- With another node the function calls the branch hash. -/
theorem rootNode (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 249) sp g)
      (rootFields link o src cap (word n)) cost s) (deep : 8 ≤ depth)
    (counts : s.regs 0 = o ∧ s.regs 2 = word n ∧ s.regs 3 = word i) (more : i < n)
    (small : 32 * n < 2 ^ 63) (room : 32 * n ≤ cap.toNat) :
    CheckedArrives p s fun u =>
      InRoot p H sp g depth I start first (Calls btcdAMD64TapBranchHashBase (root + 210) sp g)
        ((88, 8, word i) :: rootFields link o src cap (word n)) cost u ∧
        u.regs 0 = o ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 ∧ u.regs 7 = src + word (32 * i) ∧
        u.regs 6 = 32 ∧ u.regs 8 = cap - word (32 * i) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift : (word i <<< 5 : Word) = word (32 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have a0 : readLE s.mem (sp + 144) 8 = cap := h.know (144, 8, _) (.tail _ (.tail _ (.tail _
    (.head _))))
  x86_block text
  simp only [counts]
  rw [ite_eq_right (by
    rw [decide_eq_true_iff, small_int (by omega), small_int (by omega)]
    omega)]
  x86_block text
  simp only [zeroAdd, run.stack, counts, shift, a0]
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change ¬cap.toNat < (32 * i % 2 ^ 64 + 32) % 2 ^ 64
    omega)]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user h.locals code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have a1 : readLE m0 (sp + 128) 8 = src := seat.holds (128, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, addZero, run.stack, a1]
  exact ⟨h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked seat deep (enters% run) (by decide), counts.1, rfl, rfl, rfl, rfl, rfl⟩

/-- After the last node the function returns the array as a slice. -/
theorem rootLeave (user : Canonical p) (code : Linked p I start (root, btcdAMD64TapscriptRootHash))
    (h : InRoot p H sp g depth I start first (Runs (root + 249) sp g)
      (rootFields link o src cap (word n)) cost s)
    (counts : s.regs 0 = o ∧ s.regs 2 = word n ∧ s.regs 3 = word n)
    (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.regs 0 = o ∧ u.regs 3 = 32 ∧
      u.regs 1 = 32 ∧ u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have back : readLE s.mem (sp + 112) 8 = link := h.know (112, 8, _) (by field_mem)
  x86_block text
  simp only [counts]
  rw [ite_eq_left (by simp)]
  have g0 := h.get user (q := 104) (k := 8) (by decide)
  have g1 := h.get user (q := 112) (k := 8) (by decide)
  x86_block text
  simp only [run.stack]
  exact ⟨g0, g1, (congrArg BitVec.toNat back).trans_lt canonical,
    ⟨back, rfl, run.thread, run.low, run.high⟩, counts.1⟩

end BtcLean.Impl.ISA.X86.Taproot

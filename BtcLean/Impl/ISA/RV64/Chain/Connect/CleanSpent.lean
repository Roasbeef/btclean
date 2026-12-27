import BtcLean.Impl.ISA.RV64.Chain.Connect.CleanOutputs
import BtcLean.Impl.ISA.RV64.Chain.Connect.SpentOutputs

/-!
# `ConnectBlock` returns the spent outputs of the transactions

The data for the script checks has one object for each transaction. The function goes over the
objects, frees the scripts of the spent outputs and then the vector with the outputs.

Checked claims:

* `cleanObject`: one object.
* `cleanObjects`: all objects from the object `j` on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {r u w : Nat → Word}
  {m heap : Memory} {gone pre : List (Word × Nat)} {D : Word} {all : List (List (Word × Nat))}

/-- What the loop knows about the data and about the memory at the start. The blocks `pre` have
been returned in front of the loop. -/
structure CleanData (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (D : Word)
    (all : List (List (Word × Nat))) (pre : List (Word × Nat)) (m : Memory) : Prop where
  /-- The vectors of the objects. -/
  rows : SpentRows p H D all m
  /-- The program may use the objects. -/
  own : Owned p.readable p.writable 8 (D, 296 * all.length)
  /-- They are in use. -/
  taken : H.Owned m D (296 * all.length)
  /-- The returned blocks are apart from each other. -/
  gaps : (pre ++ all.flatten).Pairwise Apart
  /-- They are not in the objects. -/
  outside : ∀ g ∈ pre ++ all.flatten, Apart g (D, 296 * all.length)
  /-- They are not on the stack. -/
  away : ∀ g ∈ (D, 296 * all.length) :: (pre ++ all.flatten), Apart g (connectStack r)

/-- The blocks of one object are apart from those that have been returned before. -/
theorem CleanData.before (h : CleanData p H r D all pre m) {j : Nat} (lt : j < all.length) :
    ∀ g ∈ pre ++ (all.take j).flatten, ∀ x ∈ all[j], Apart g x := by
  have split : all.flatten = (all.take j).flatten ++ (all[j] ++ (all.drop (j + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.flatten_append, ← List.drop_eq_getElem_cons lt,
      List.take_append_drop]
  have gaps := h.gaps
  rw [split, ← List.append_assoc] at gaps
  exact fun g mem x inside => (List.pairwise_append.mp gaps).2.2 g mem x
    (List.mem_append_left _ inside)

/-- The blocks of an object are among all blocks. -/
theorem flatten_row {j : Nat} (lt : j < all.length) {g : Word × Nat} (mem : g ∈ all[j]) :
    g ∈ all.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem lt, mem⟩

/-- One more object. -/
theorem flatten_next {j : Nat} (lt : j < all.length) :
    (all.take (j + 1)).flatten = (all.take j).flatten ++ all[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem lt]
  simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil]

/-- The step from one object to the next. -/
theorem cleanNext {u : Nat → Word} {heap : Memory} {j n : Nat} {back : List (Word × Nat)}
    (code : Loaded p connectFrees heap) (lt : j < n) (small : 296 * n < 2 ^ 64)
    (regs : CleanRegs r u D n j) (now : Freed H r m back heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4190#64, u, heap⟩ fun out =>
      CleanRegs r out.regs D n (j + 1) ∧ Freed H r m back out.mem ∧
        (j + 1 < n ∧ out.pc = coreRV64ConnectBlockBase + 4118#64 ∨
          j + 1 = n ∧ out.pc = coreRV64ConnectBlockBase + 4198#64) := by
  obtain ⟨next, last⟩ := row_next (s := 296) (b := D) (j := j) (k := n) (by decide) small lt
  have u20 := regs.u20
  have u22 := regs.u22
  rv_run code
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [← BitVec.add_assoc, next] at yes
    have done := last.mp yes
    refine .done ⟨regs.next ?_ ?_, now, .inr ⟨done, rfl⟩⟩
    · change D + (BitVec.ofNat 64 (296 * j) + 296#64) = _
      rw [← BitVec.add_assoc, next]
    · clear u20 u22
      rv_keeps
  · rw [← BitVec.add_assoc, next] at no
    have more : j + 1 < n := by
      have := mt last.mpr no
      omega
    refine .done ⟨regs.next ?_ ?_, now, .inl ⟨more, rfl⟩⟩
    · change D + (BitVec.ofNat 64 (296 * j) + 296#64) = _
      rw [← BitVec.add_assoc, next]
    · clear u20 u22
      rv_keeps

/-- One object. -/
theorem cleanObject {u : Nat → Word} {heap : Memory} {j : Nat}
    (cover : lib.Covers (heapLibrary H)) (host : Host p lib cell m)
    (code : Loaded p connectFrees m) (stack : Owned p.readable p.writable 16 (connectStack r))
    (data : CleanData p H r D all pre m) (lt : j < all.length)
    (regs : CleanRegs r u D all.length j)
    (now : Freed H r m (pre ++ (all.take j).flatten) heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4118#64, u, heap⟩ fun out =>
      CleanRegs r out.regs D all.length (j + 1) ∧
        Freed H r m (pre ++ (all.take (j + 1)).flatten) out.mem ∧
          (j + 1 < all.length ∧ out.pc = coreRV64ConnectBlockBase + 4118#64 ∨
            j + 1 = all.length ∧ out.pc = coreRV64ConnectBlockBase + 4198#64) := by
  have vectors := data.rows j lt
  have own := data.own
  have wrap : D.toNat + 296 * all.length ≤ 2 ^ 64 := own.read.1
  have small : 296 * all.length < 2 ^ 64 := by omega
  have dataOff : Apart (D, 296 * all.length) (connectStack r) := data.away _ (.head _)
  have part : Part (D + BitVec.ofNat 64 (296 * j + 264), 24) (D, 296 * all.length) :=
    part_slice (by omega)
  have offGone : ∀ g ∈ pre ++ (all.take j).flatten, Apart g (D, 296 * all.length) := by
    intro g mem
    refine data.outside g ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ mem
    · obtain ⟨row, inside, block⟩ := List.mem_flatten.mp mem
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨row, List.mem_of_mem_take inside, block⟩)
  have header : Copy m heap (D + BitVec.ofNat 64 (296 * j + 264))
      (D + BitVec.ofNat 64 (296 * j + 264)) 24 :=
    now.since.kept (taken_part data.taken part) (fun g mem => (offGone g mem).mono_right part)
      (by simpa using ((dataOff.symm.mono (show Part (cleanStack r) (connectStack r) by
        region)).mono_right part))
  obtain ⟨next, last⟩ := row_next (s := 296) (b := D) (j := j) (k := all.length) (by decide)
    small lt
  have at_ : D + BitVec.ofNat 64 (296 * j + 264) = u 20 + 264#64 := by
    rw [regs.u20, BitVec.add_assoc, BitVec.ofNat_add]
  have object : Owned p.readable p.writable 8 (u 20, 296) := by
    rw [regs.u20]
    refine ⟨⟨?_, own.read.field (296 * j) 296 (by omega)⟩, own.write.field (296 * j) 296 (by omega)⟩
    have := own.aligned
    dsimp only at this ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [at_] at header vectors
  have u20 := regs.u20
  have u22 := regs.u22
  rw [← u20] at next
  rw [← u22] at last
  have code' := code.frozen now.same
  rcases vectors with ⟨none, first, stop, -⟩ | ⟨b, outs, eq, first, stop, edge, outputs⟩
  · have first' : readLE heap (u 20 + 264#64) 8 = 0#64 := (read_copied (copy_head header
      (k := 8) (by omega))).trans first
    have stop' : readLE heap (u 20 + 272#64) 8 = 0#64 := by
      have shift : u 20 + 264#64 + 8#64 = u 20 + 272#64 := by
        rw [BitVec.add_assoc]
        rfl
      have := copy_slice (o := 8) (k := 8) header (by decide)
      change Copy m heap (u 20 + 264#64 + 8#64) (u 20 + 264#64 + 8#64) 8 at this
      rw [shift] at this stop
      exact (read_copied this).trans stop
    have same : (all.take (j + 1)).flatten = (all.take j).flatten := by
      rw [flatten_next lt, none, List.append_nil]
    rw [same]
    generalize place : u 20 = c at *
    rv_run code'
    rv_run code'
    refine (cleanNext code' lt small (regs.after ?_) now).mono fun _ done => done
    clear u20 u22
    rv_keeps
  · have first' : readLE heap (u 20 + 264#64) 8 = b := (read_copied (copy_head header
      (k := 8) (by omega))).trans first
    have stop' : readLE heap (u 20 + 272#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) := by
      have shift : u 20 + 264#64 + 8#64 = u 20 + 272#64 := by
        rw [BitVec.add_assoc]
        rfl
      have := copy_slice (o := 8) (k := 8) header (by decide)
      change Copy m heap (u 20 + 264#64 + 8#64) (u 20 + 264#64 + 8#64) 8 at this
      rw [shift] at this stop
      exact (read_copied this).trans stop
    have some := outputs.some
    have size := outputs.small
    unfold largeLimit at size
    have distinct : b ≠ b + BitVec.ofNat 64 (40 * outs.length) := by
      intro same
      have := congrArg BitVec.toNat (add_left_cancel ((BitVec.add_zero b).trans same))
      rw [toNat_small (a := 40 * outs.length) (by omega)] at this
      change 0 = 40 * outs.length at this
      omega
    have row : all[j] = outputRanges b outs := eq
    have offStack : ∀ x ∈ outputRanges b outs, Apart x (connectStack r) := fun x mem =>
      data.away x (.tail _ (List.mem_append_right _ (flatten_row lt (row ▸ mem))))
    have vector : CleanVector p H r b outs (pre ++ (all.take j).flatten) m :=
      ⟨outputs, offStack, fun g mem x inside => data.before lt g mem x (row ▸ inside)⟩
    generalize place : u 20 = c at *
    rv_run code'
    refine leads_branch (fun yes => absurd yes distinct) fun _ => ?_
    refine name_regs fun w regs' => ?_
    have w9 : w 9 = b := by subst regs'; rfl
    have w21 : w 21 = b + BitVec.ofNat 64 (40 * outs.length) := by subst regs'; rfl
    replace regs : CleanRegs r w D all.length j := regs.after (by
      subst regs'
      clear u20 u22
      rv_keeps)
    clear regs'
    refine (cleanOutputs (k := 0) cover host code stack vector some regs
      (by rw [w9, Nat.mul_zero, BitVec.add_zero]) w21 (by simpa [rowBlocks] using now)).bind ?_
    rintro ⟨pc, q, out⟩ ⟨regs, now, atEnd⟩
    dsimp only at regs now atEnd ⊢
    subst atEnd
    have rows : ∀ g ∈ rowBlocks (outputScripts outs), g ∈ all.flatten := fun g mem =>
      flatten_row lt (row ▸ by rw [outputRanges_eq]; exact .tail _ mem)
    have offGone : ∀ g ∈ pre ++ (all.take j).flatten ++ rowBlocks (outputScripts outs),
        Apart g (D, 296 * all.length) := by
      intro g mem
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_append.mp mem with mem | mem
        · exact data.outside g (List.mem_append_left _ mem)
        · obtain ⟨one, inside, block⟩ := List.mem_flatten.mp mem
          exact data.outside g (List.mem_append_right _
            (List.mem_flatten.mpr ⟨one, List.mem_of_mem_take inside, block⟩))
      · exact data.outside g (List.mem_append_right _ (rows g mem))
    rw [at_] at part
    have header : Copy m out (c + 264#64) (c + 264#64) 24 :=
      now.since.kept (taken_part data.taken part) (fun g mem => (offGone g mem).mono_right part)
        (by simpa using ((dataOff.symm.mono (show Part (cleanStack r) (connectStack r) by
          region)).mono_right part))
    have first' : readLE out (c + 264#64) 8 = b :=
      (read_copied (copy_head header (k := 8) (by omega))).trans first
    have edge' : readLE out (c + 280#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) := by
      have shift : c + 264#64 + 16#64 = c + 280#64 := by
        rw [BitVec.add_assoc]
        rfl
      have := copy_slice (o := 16) (k := 8) header (by decide)
      change Copy m out (c + 264#64 + 16#64) (c + 264#64 + 16#64) 8 at this
      rw [shift] at this edge
      exact (read_copied this).trans edge
    have live : H.block out b (40 * outs.length) :=
      now.since.still (by omega) outputs.nonzero outputs.live (fun g mem => by
        have head : (b, 40 * outs.length) ∈ outputRanges b outs := by
          rw [outputRanges_eq]
          exact .head _
        rcases List.mem_append.mp mem with mem | mem
        · exact vector.2.2 g mem _ head
        · have gaps := outputs.gaps
          rw [outputRanges_eq] at gaps
          exact ((List.pairwise_cons.mp gaps).1 g mem).symm) now.sizes
    have code' := code.frozen now.same
    have nonzero := outputs.nonzero
    have u2 := regs.u2
    have q20 : q 20 = c := regs.u20.trans u20.symm
    rv_run code'
    refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
    rv_run code'
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64ConnectBlockBase + 4190#64 := by subst regs'; rfl
    have w10 : w 10 = b := by subst regs'; rfl
    have w11 : w 11 = BitVec.ofNat 64 (40 * outs.length) := by
      subst regs'
      change b + BitVec.ofNat 64 (40 * outs.length) - b = _
      exact add_sub_cancel_word _ _
    replace regs : CleanRegs r w D all.length j := regs.after (by
      subst regs'
      clear q20 u2
      rv_keeps)
    clear regs' q20 u2
    have below : w 2 - 4096#64 = r 2 - 7216#64 := by rw [regs.u2, BitVec.sub_sub]; rfl
    have call := leads_delete (r := w) (n := 40 * outs.length) cover (by rw [w1]; decide)
      (by rw [below]; region) w11 (by omega) (w10 ▸ live)
    refine leads_handed call host.keep ?_
    rw [w1, w10, below]
    rintro q' last top saved - release still
    have blockOff : Apart (b, 40 * outs.length) (connectStack r) :=
      offStack _ (by rw [outputRanges_eq]; exact .head _)
    have now := now.freed release still blockOff (by omega)
    replace now : Freed H r m (pre ++ (all.take (j + 1)).flatten) last :=
      now.same_blocks fun g => by
        rw [flatten_next lt, row, outputRanges_eq]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
        constructor
        · rintro (h | h | h | h)
          exacts [.inl h, .inr (.inl h), .inr (.inr (.inr h)), .inr (.inr (.inl h))]
        · rintro (h | h | h | h)
          exacts [.inl h, .inr (.inl h), .inr (.inr (.inr h)), .inr (.inr (.inl h))]
    exact cleanNext (code.frozen now.same) lt small (regs.after (by rv_keeps)) now

/-- All objects from the object `j` on. -/
theorem cleanObjects {u : Nat → Word} {heap : Memory} {j : Nat}
    (cover : lib.Covers (heapLibrary H)) (host : Host p lib cell m)
    (code : Loaded p connectFrees m) (stack : Owned p.readable p.writable 16 (connectStack r))
    (data : CleanData p H r D all pre m) (lt : j < all.length)
    (regs : CleanRegs r u D all.length j)
    (now : Freed H r m (pre ++ (all.take j).flatten) heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 4118#64, u, heap⟩ fun out =>
      CleanRegs r out.regs D all.length all.length ∧ Freed H r m (pre ++ all.flatten) out.mem ∧
        out.pc = coreRV64ConnectBlockBase + 4198#64 := by
  refine (cleanObject cover host code stack data lt regs now).bind ?_
  rintro ⟨pc, q, out⟩ ⟨regs', now', (⟨less, atHead⟩ | ⟨last, atEnd⟩)⟩
  · dsimp only at atHead
    subst atHead
    exact cleanObjects cover host code stack data less regs' now'
  · dsimp only at atEnd
    subst atEnd
    rw [last] at regs' now'
    rw [List.take_length] at now'
    exact .done ⟨regs', now', rfl⟩
termination_by all.length - j

end BtcLean.Impl.ISA.RV64.Chain
